import ATG.Geometry.OddCycleHolonomy

/-! Volume XI, Chapter XLVI. Exact certificates over the Chapter XL rationals. -/
namespace ATG.Geometry.HypergraphTuranSOS
open ATG.Geometry.CopositiveGraphBound ATG.Geometry.OddCycleHolonomy Lean.Grind Std

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/- A binary trie collects like monomials. Paths consume the low bits first. -/
private inductive Poly where
  | nil
  | leaf (w : Int)
  | fork (l r : Poly)

private def bump (w : Int) : Poly → Poly
  | .nil => .leaf w
  | .leaf a => .leaf (a+w)
  | .fork a b => .fork (bump w a) b

private def plus : Poly → Poly → Poly
  | .nil, y => y
  | x, .nil => x
  | .leaf a, .leaf b => .leaf (a+b)
  | .fork a b, .fork c d => .fork (plus a c) (plus b d)
  | .leaf w, .fork a b => .fork (bump w a) b
  | .fork a b, .leaf w => .fork (bump w a) b

private def single (w : Int) (k : Nat) : Nat → Poly
  | 0 => .leaf w
  | n+1 => if k % 2 = 0 then .fork (single w (k/2) n) .nil
           else .fork .nil (single w (k/2) n)

private def zero : Poly → Bool
  | .nil => true
  | .leaf w => w == 0
  | .fork l r => zero l && zero r

private abbrev Pair := Nat × Nat
private def key (i j : Nat) :=
  let i := i%14
  let j := j%14
  if i < j then 16*i+j else 16*j+i
private abbrev G := Fin 14
private def group := List.finRange 14
private def act (r : G) (i : Nat) :=
  7*((i%14)/7) + (r.val + (if r.val < 7 then i%14 else 14-i%14))%7

private def image (g : G) (a : Pair) := key (act g a.1) (act g a.2)
private def code (a b : Nat) := if a < b then 256*a+b else 256*b+a
private def rep (a b : Pair) (g : G) := code (image g a) (image g b)
private def best (a b : Pair) :=
  group.foldr (fun g k => min (rep a b g) k) (rep a b 0)

private def mon (w : Int) (a b : Pair) := single w (best a b) 16

private inductive Term where
  | four (w i j k l : Nat)
  | prod (w i j k a b c : Nat)

private def prodP (w : Int) (a b c x y z : Pair) :=
  plus (plus (mon w a x) (plus (mon w a y) (mon (-w) a z)))
    (plus (plus (mon w b x) (plus (mon w b y) (mon (-w) b z)))
          (plus (mon (-w) c x) (plus (mon (-w) c y) (mon w c z))))

private def column : Term → Poly
  | .four w i j k l =>
    let p := fun a b => (a,b)
    plus (plus (mon w (p i j) (p i j)) (mon w (p k l) (p k l)))
      (plus (mon (2*w) (p i l) (p j k))
        (plus (mon (-(w:Int)) (p i k) (p i k)) (mon (-(w:Int)) (p j l) (p j l))))
  | .prod w i j k a b c =>
    let p := fun s t => (s,t)
    prodP w (p i j) (p j k) (p i k) (p a b) (p b c) (p a c)

private def collect {α : Type} (f : α → Poly) : List α → Poly
  | [] => .nil
  | a::t => plus (f a) (collect f t)

private def edges : List Pair :=
  [(0, 1), (7, 9), (0, 7), (1, 2), (8, 10), (1, 8), (2, 3), (9, 11), (2, 9), (3, 4), (10, 12), (3,
   10), (4, 5), (11, 13), (4, 11), (5, 6), (12, 7), (5, 12), (6, 0), (13, 8), (6, 13)]

private def rest : List Pair :=
  [(0, 2), (0, 3), (0, 4), (0, 5), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (1, 3), (1,
   4), (1, 5), (1, 6), (1, 7), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13), (2, 4), (2, 5), (2, 6),
   (2, 7), (2, 8), (2, 10), (2, 11), (2, 12), (2, 13), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3,
   11), (3, 12), (3, 13), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 12), (4, 13), (5, 7), (5,
   8), (5, 9), (5, 10), (5, 11), (5, 13), (6, 7), (6, 8), (6, 9), (6, 10), (6, 11), (6, 12), (7,
   8), (7, 10), (7, 11), (7, 13), (8, 9), (8, 11), (8, 12), (9, 10), (9, 12), (9, 13), (10, 11),
   (10, 13), (11, 12), (12, 13)]

private def den : Nat := 414912760184993616194421583866624910121520

-- Each line is a positive integer times B(i,j,k,l) or T(i,j,k)T(a,b,c).
-- The independently expanded copy is ratio7 in scripts/data/47_turan.json.
private def cert : List Term := [
  .four 57161270233170296819045731079411384937631688 0 2 4 9,
  .four 182597671601351284022238277267810669371895020 0 2 6 3,
  .four 127864131867812667419004991863841200906805064 0 2 6 9,
  .four 7315222929207259776164005881563219810317452 0 2 6 12,
  .four 72697366191294756860373758852236338942094711 0 3 1 4,
  .four 85861185002531450429265288538003490592663274 0 3 1 10,
  .four 37009817663873100895633868428288590603680626 0 3 7 10,
  .four 93566338724279745477855549640166368188912256 0 8 6 10,
  .four 304945638574264033273473865711262698331312956 0 8 7 10,
  .four 107579103714959697876106592108789991178826172 0 8 7 13,
  .four 101020859343071966539500729867089354775260490 0 9 1 11,
  .four 268553932193591875396206013186770878961545744 0 9 6 11,
  .four 42021534336337566251021521193558099753090164 0 10 1 12,
  .four 349267119413729939440862978734825279650920478 0 10 7 8,
  .prod 6428519206638773387057051461268446764431316 0 10 8 7 6 12,
  .prod 53400617832941756153982713547611235453423102 0 13 8 10 4 12,
  .prod 6322942716871286536417903864801844645217208 7 9 8 11 0 13,
  .prod 131995673161429298786084995410870987113960934 7 10 8 7 8 12,
  .prod 567152886279505430841790724335618800122560 7 3 9 8 12 10,
  .prod 9214850379657184009309374246771153543690362 0 10 1 1 2 10,
  .prod 106283596382393092823836714937706392005682058 0 4 3 2 8 3,
  .prod 16979015914009765372997099598503639914330984 0 2 1 8 5 13,
  .prod 13142108917231879543279537034950713765817256 0 9 1 7 10 8,
  .prod 74825292938184506384525081403971053911658388 0 4 3 8 7 10,
  .prod 10169102988406973706282381644965536290821300 0 1 7 7 3 12,
  .prod 6065493127245799247057232742475635707051456 0 6 9 7 1 9,
  .prod 18744888057045588732700823937107081490381560 0 11 9 1 7 2,
  .prod 159439227122462816676381901068757915362852 0 8 10 3 12 4,
  .prod 53011344458853376433893130172699553366229514 7 1 9 3 0 6,
  .prod 34142036230981794228510607882015659934457594 0 3 1 4 3 8,
  .prod 37649827495570316290800882959252582491581130 0 1 7 4 10 5,
  .prod 89616680406313423824174227675714183327689468 0 7 1 8 5 13,
  .prod 20737175597612083259775731320634019233946176 0 7 1 8 3 13,
  .prod 17527510170424282649919994251581029260215316 0 2 7 8 13 10,
  .prod 14064181735544919510244861837482501424841124 0 8 7 8 13 10,
  .prod 19864636688569143766444606990873237000895666 0 12 10 4 8 11,
  .prod 60177127153235619797585612266706251476935358 7 10 8 2 10 9,
  .prod 44717242325923845957300991137357830848218704 7 3 9 8 1 10,
  .prod 6233860434645319916160738492768782732741134 7 10 9 4 1 8,
  .prod 108132108665871635192767464702100929933278730 0 3 1 8 3 10,
  .prod 7156390204770746254479131386902505636117182 0 10 1 7 5 12,
  .prod 17447333257354200879619943606487732846538632 0 8 2 4 10 5,
  .prod 7247239959510026009533708572021103297384816 0 10 2 7 1 9,
  .prod 5648402674964525073049706220712562823946674 0 1 3 10 4 12,
  .prod 4714138414335454977218417122281935989110288 0 1 3 10 13 12,
  .prod 3669767622714285263972735773092674440252078 0 4 3 8 3 13,
  .prod 2659162685414456749162909011028842431674976 0 8 3 7 11 12,
  .prod 58029816031511633269568217553728986566433880 0 11 3 3 5 10,
  .prod 8891550549039321679040143465992304237958740 0 11 3 3 1 10,
  .prod 45875273872562703013966307644114051581241532 0 12 3 8 9 13,
  .prod 55391505248133831293026105617208708724592550 0 12 3 8 0 13,
  .prod 61967430621533066662925673092088527731730204 0 10 7 4 9 7,
  .prod 72840756972638678981889071825525810352948614 0 1 8 8 0 13,
  .prod 6763181702962293316616256806639288652208566 0 3 8 7 8 12,
  .prod 15106063102899628146310203295063685491194412 0 2 10 9 5 11,
  .prod 4930593466472780122910388636388343996684582 0 5 10 7 10 9,
  .prod 15069167970146084894861941624936551321851198 0 9 10 10 4 12,
  .prod 128844767289033361203782848156090349300878324 0 11 10 3 1 4,
  .prod 22208966279452202563968818018330648245693712 7 2 8 11 7 13,
  .prod 6956534781274987131847717194826921715707300 7 3 8 7 8 12,
  .prod 4600529049185063114255741842668252632551894 7 4 9 9 2 12,
  .prod 19120701802054844579419300394981748690156768 7 0 10 7 10 9,
  .prod 11150796369377492038122291856317066650511786 7 5 10 7 13 9,
  .prod 57107975396943586223158471890132400929381714 0 10 1 0 11 6,
  .prod 56741545961351496906005337948860321767119560 0 7 2 1 7 8,
  .prod 100791869734710171349313069854713853728253816 0 1 3 2 0 3,
  .prod 41515420757809692636350232077541653281987588 0 4 3 1 4 2,
  .prod 29778794149798555283333038102093108043191460 0 8 3 10 0 12,
  .prod 83842653676684708497973020353534912324081098 0 11 3 0 3 6,
  .prod 3646782382847640494620819681309124964566834 0 2 7 2 1 3,
  .prod 3006978248104585724101028392378352448583794 0 10 7 8 3 13,
  .prod 5660261781092449864160885210655776609600608 0 10 7 8 2 13,
  .prod 64361709422357588405288110220711616028406342 0 10 8 0 8 6,
  .prod 32328643999801602959381831161229175945924684 0 12 8 2 11 3,
  .prod 33414458331238984842173110955116645987944234 0 3 9 7 8 12,
  .prod 25307800646364544384381701467794653448176778 0 12 9 0 9 1,
  .prod 30389627411434438111418538744038970904182660 0 4 10 8 7 13,
  .prod 4662117213979149695695074484497393119432984 0 5 10 4 0 11,
  .prod 481904258094649415557243433311176605659284 0 7 10 1 11 8,
  .prod 30226514460308296167606674800842282803142538 0 11 10 2 6 3,
  .prod 1609627085624696338734147687274732856588816 0 13 10 9 12 11,
  .prod 8016136350743731466464918202843047395919284 7 0 8 6 12 13,
  .prod 8853605929615895243024851233328059694187550 7 1 9 10 4 12,
  .prod 78390257920194463038243980797835746512857584 7 3 9 1 12 8,
  .prod 29521950723388053841919704079379969987874014 7 3 9 11 8 13,
  .prod 35480114731461649119278213805203533059014872 0 2 1 1 11 8,
  .prod 138126697512889361701072196441237289067250778 0 4 1 6 12 13,
  .prod 212005874714873070985820673329659853315945608 0 7 1 0 13 1,
  .prod 198764046767294205788733623826994798958074 0 9 1 6 11 13,
  .prod 36441903888554308183060349547630692315823208 0 10 1 6 2 13,
  .prod 24689236617932526185214820512537715181563760 0 7 2 3 7 10,
  .prod 2188840520424828465198162791981770612986200 0 8 2 5 2 12,
  .prod 58462776811093697880390738921340065288204090 0 8 2 5 3 6,
  .prod 5689415193529331189661552575766250083898890 0 11 2 1 6 8,
  .prod 75448341330341617836054658704902896750130172 0 1 3 4 6 11,
  .prod 6198363838481780762118947491456010055516434 0 1 3 8 7 10,
  .prod 58689767863576924096110901975727459737876278 0 1 3 0 5 7,
  .prod 30634366110432963272033247636124158670479886 0 7 3 1 7 2,
  .prod 28787069014015002440959767257513032068602970 0 12 3 2 0 9,
  .prod 291926028462012585674385360248246833085555688 0 1 7 0 5 7,
  .prod 30406046399930929530384506714592242237666512 0 2 7 0 5 7,
  .prod 151189952300289787878065541678199434410596 0 3 7 6 3 13,
  .prod 60155879757107990814187100107019439700347548 0 3 7 1 12 9,
  .prod 143537283510616277709083423873499644818915390 0 3 7 1 5 2,
  .prod 6163242157388244469967927882795915763548580 0 10 7 6 11 8,
  .prod 2574599552777632156746911411786222491557616 0 1 8 4 6 11,
  .prod 24195428810844060986998468560846938800053688 0 4 8 2 8 3,
  .prod 4872952698853796534429119536996822099163486 0 4 8 2 5 9,
  .prod 43404509732566904776892784387651897830269424 0 6 8 10 6 12,
  .prod 114911484179078925720989382585257260320892818 0 7 8 3 7 10,
  .prod 31384817882697057063931245018972541650530904 0 7 8 5 0 12,
  .prod 50522253746150558904320900120408003277114134 0 12 8 1 3 8,
  .prod 15400840697021593267046713266246700416379472 0 12 8 1 6 2,
  .prod 4773646363861495155383057807125440956992994 0 1 9 4 6 11,
  .prod 71220376799495766279103247239383907811494684 0 1 9 0 13 7,
  .prod 59021588866903682976805088961120912325540090 0 2 10 1 7 8,
  .prod 11495097375939825699997854064297742029223088 0 5 10 6 10 13,
  .prod 34114999630850745612836970170531719207445212 0 8 10 4 10 5,
  .prod 89521069901790009356059539267078387024302858 0 13 10 0 10 6,
  .prod 33359997338458184123030857708463882091754618 7 0 8 4 7 11,
  .prod 59447794245430497476310517903565652674860924 7 2 8 4 12 11,
  .prod 164347674299120929226023356450150144137808816 7 4 8 8 7 10,
  .prod 8176380770149797910936543422931723181594126 7 9 8 5 7 6,
  .prod 28812316059208463638917025658745030375810700 7 9 8 3 0 10,
  .prod 100930131884022760003900657920625961006710230 7 1 9 7 11 9,
  .prod 25413172310924979558694252197040770702240202 7 1 9 0 12 7,
  .prod 16013256270770923942786170415757454871449494 7 3 9 0 12 7,
  .prod 1083870480080819212422198070605003950213798 7 4 9 2 0 9,
  .prod 78497796760591039444722032108238206323489928 7 4 9 7 5 9,
  .prod 166942500428007831918322867429806027481776402 7 8 9 7 13 9,
  .prod 43524356097158476549719789038823773154041034 7 10 9 7 11 9,
  .prod 21442967521048188409223029763768196394137660 7 1 10 0 10 7,
  .prod 23441055916502588673749529340225922772578082 7 11 10 5 9 6,
  .prod 38545945253201511496669696369230029218916454 7 11 10 2 5 9,
  .prod 46808870458042296115867251949851990315785738 7 11 10 6 10 13,
  .prod 17751925706433817708475929300243926649464542 0 3 1 11 12 13,
  .prod 87265622682874282649970216882027012763066600 0 3 1 0 4 1,
  .prod 159390604238582488826919790854394961429416062 0 3 1 0 9 1,
  .prod 207364357644567176446191515861704985017977874 0 3 1 0 10 1,
  .prod 10694989932712530401949616787007693462631024 0 4 1 0 8 7,
  .prod 58986240361385288427606862582412840479979092 0 9 1 0 5 1,
  .prod 31864425002302859989641500692937613993739114 0 9 1 2 12 3,
  .prod 2145728223891642429735324574448386437147272 0 10 1 1 4 8,
  .prod 12252018368727056484578810928811619043927522 0 10 1 7 2 11,
  .prod 23551503205994844989641393299147646280718204 0 10 1 0 5 10,
  .prod 4351495830344953193652895581967187641621972 0 11 1 1 7 8,
  .prod 69236270814898288386081697921391123218537708 0 1 2 7 1 9,
  .prod 14818953575179340102237337472576061181559720 0 3 2 8 2 10,
  .prod 40339481383322764276035316608246952335510910 0 3 2 7 1 9,
  .prod 62446850669772135923440549776900276945577012 0 4 2 0 2 7,
  .prod 17947927883323864926561762208504532924131800 0 4 2 8 7 13,
  .prod 187677243265432313580793950429391454958336100 0 7 2 2 0 9,
  .prod 12667347635949630939213448199906041412180078 0 8 2 4 7 11,
  .prod 1613749785227879980505495876644425381271772 0 10 2 4 7 5,
  .prod 49097274403352706173929812628994622784709194 0 10 2 0 2 7,
  .prod 26342309830970112031152524777211756033566038 0 11 2 2 0 9,
  .prod 15419461389139686671611977709914485190387228 0 11 2 3 8 4,
  .prod 22684685947221845374218096391813417164168504 0 1 3 5 0 12,
  .prod 101758471424862004436818088920048392151724784 0 4 3 5 3 12,
  .prod 29139805253899314480490876237235469839800982 0 7 3 10 1 12,
  .prod 13860198041654744558023128207866935688553384 0 8 3 5 2 6,
  .prod 107868658904539848243362212941764126083834898 0 11 3 7 5 9,
  .prod 118998025407680806105500572056110586487874786 0 11 3 1 4 8,
  .prod 179772893700694767800916365855683792576096582 0 3 7 0 10 7,
  .prod 45968446645864402356988560268401315338856956 0 10 7 0 11 7,
  .prod 40619552774714758718161223623735646227499514 0 2 8 10 4 12,
  .prod 54369148715321789709357507922954059941005618 0 2 8 10 6 12,
  .prod 46672092798282948576438245730418819020396588 0 4 8 7 6 12,
  .prod 68227730347742222713219658791460435357572772 0 5 8 3 9 4,
  .prod 67475954566863405243535496082288387423162510 0 6 8 8 0 13,
  .prod 10371581017466168363505431590016640187796214 0 6 8 5 0 12,
  .prod 20821243015386844046238336349240227070943052 0 7 8 4 2 11,
  .prod 26371079171338910979049542539195573192340392 0 9 8 8 12 13,
  .prod 95475949493827061876416702147259679479240564 0 10 8 5 8 12,
  .prod 40588824552951109738258457105038176534650746 0 12 8 6 1 13,
  .prod 5102992846857820685705997015034429596446702 0 12 8 2 0 9,
  .prod 209978646056822583118614998252999735095929610 0 13 8 0 8 6,
  .prod 17045769593039403026006264894305318213524338 0 13 8 4 6 11,
  .prod 180766229101677530215605369376330883082016390 0 1 9 2 0 9,
  .prod 304087851406262105370746170106525218231303686 0 2 9 0 9 1,
  .prod 389218593981791228279418809153020244950896 0 2 9 6 4 13,
  .prod 5896339854325415200447280468764209425678236 0 5 9 2 0 9,
  .prod 7772366286614723986244331218211969151593418 0 6 9 2 0 9,
  .prod 75594841263065041712477699015490811084689456 0 6 9 8 0 13,
  .prod 79148137120212992635961996859320631668952874 0 10 9 6 2 13,
  .prod 95943576720548327787331359255076894684955992 0 11 9 2 0 9,
  .prod 27962933232364798611519857130342723791078084 0 12 9 2 0 9,
  .prod 62339141499193825228720080499178690622292330 0 1 10 8 0 13,
  .prod 37858546086995189074652768832990000736553984 0 1 10 4 0 5,
  .prod 55135985190885172610442530170253853356504402 0 3 10 7 8 12,
  .prod 32394661282366287339844659698823570559426818 0 4 10 0 10 7,
  .prod 82526105773155496641643568364441461216759876 0 4 10 3 0 10,
  .prod 4008798403578405698568533939240791481202222 0 5 10 9 8 11,
  .prod 20381418403632236438122575033368784116837292 0 5 10 0 10 6,
  .prod 462617033089245795870889022135319178453338 0 6 10 3 0 10,
  .prod 122452383460295182081169329514476594668332314 0 7 10 10 0 12,
  .prod 67341647213917613559782949539199659948616562 0 8 10 0 10 1,
  .prod 39031669440927462886386050337901038089708654 0 8 10 9 8 11,
  .prod 23238771360277967808232022052447794220432850 0 9 10 6 4 13,
  .prod 9647107176438120125407429144894744111115030 0 9 10 3 0 10,
  .prod 26378591065787070743216474631876307524400244 0 9 10 6 3 13,
  .prod 41799654150360961095562685955422604044472032 0 12 10 0 10 7,
  .prod 25210910245281108767863318158876303709291700 0 12 10 4 10 5,
  .prod 89772306070304755299578300132679915577240544 0 12 10 11 10 13,
  .prod 8990594351628383154880386914743613602941060 0 13 10 2 4 9,
  .prod 26962921647037269712598072944208724343195480 0 13 10 0 10 7,
  .prod 12386040015604144837669979032348980847650224 7 0 8 2 7 3,
  .prod 14863906930191537188200265510302175030075148 7 2 8 0 10 6,
  .prod 25358743230981139935341126790789017731170088 7 2 8 0 13 1,
  .prod 55626197245971714858231482901873873289867942 7 2 8 0 10 1,
  .prod 45379511677315180570115624708412592279962640 7 4 8 3 0 10,
  .prod 14407451152699996838722669463937030640413678 7 4 8 9 6 11,
  .prod 47651097143419546831552634833134963524522992 7 10 8 1 12 2,
  .prod 104171722424850181845877333307638853557808720 7 11 8 8 7 13,
  .prod 219684205572301306352581416302866322600831660 7 3 9 7 4 9,
  .prod 71088633711390801420865994668268986892707514 7 3 9 2 6 9,
  .prod 4380381073351179254378507447286398644954858 7 8 9 5 3 12,
  .prod 37242897102553043163996362441193770917542392 7 8 9 4 12 11,
  .prod 33236988563656582048614753474243672279296892 7 0 10 1 7 2,
  .prod 184351806485654892653627489959467655245068154 7 1 10 8 7 10,
  .prod 38167671489271894532991684015625372504074944 7 1 10 4 10 5,
  .prod 33246436237400818131812658450614258505039174 7 5 10 8 12 13,
  .prod 29102382992010628150833166658674906088614028 7 11 10 8 7 10,
  .prod 127490445197770449445113252277902815114450254 0 2 1 0 13 1,
  .prod 11293103677561121627090435879460936275221234 0 3 1 10 3 11,
  .prod 38152398199501440058145957827607985306835592 0 3 1 6 3 10,
  .prod 80418479317510829027719638037217813331424806 0 3 1 7 5 9,
  .prod 105004956295608621175519676820829549488845194 0 4 1 0 13 1,
  .prod 67018846764928012621742683379504671070057394 0 4 1 0 2 4,
  .prod 31015311127945937764717520531060948509874204 0 7 1 6 4 13,
  .prod 89777208817041614290233914997850664890279224 0 7 1 1 11 8,
  .prod 58416269783583786091220748569349743025038354 0 9 1 0 13 1,
  .prod 22551612147933456118627779817045435670979546 0 9 1 0 10 1,
  .prod 105376838633507422859701220629635453443654842 0 9 1 0 12 1,
  .prod 24188351714363600402350167071352688147890120 0 9 1 8 3 11,
  .prod 5710675323158776243726855606878401544955418 0 10 1 8 9 13,
  .prod 155110791910213326609646691707248202050310846 0 10 1 1 5 8,
  .prod 20850573771193730666196180541598170139697816 0 10 1 3 5 7,
  .prod 31533943580484701244151118840706482484916220 0 10 1 3 13 7,
  .prod 100987073234801480125437647157405727945478096 0 11 1 6 10 9,
  .prod 70712367630796868664214689076176994269881406 0 11 1 6 12 9,
  .prod 23002226245180250724505059030168395382841212 0 4 2 7 13 9,
  .prod 76230506749329840461136609897989716571848252 0 1 3 4 1 5,
  .prod 9306702267054235432605298485935336529984098 0 4 3 7 13 9,
  .prod 77212928350025792305783808769434907867504222 0 5 3 7 13 9,
  .prod 69892825447424258418701004060311368200977528 0 7 3 9 0 11,
  .prod 81411369924469702815103824951560125151338222 0 7 3 4 1 5,
  .prod 92674147778837919452674278791282242087943466 0 8 3 3 0 10,
  .prod 67403265745432894377586747749736962219580760 0 8 3 1 7 2,
  .prod 67094308463353473084581012357610351204555774 0 11 3 2 8 9,
  .prod 23125151914068408861816220028231420111279842 0 11 3 8 6 10,
  .prod 21696208080603583464060067266322605716332648 0 11 3 4 1 5,
  .prod 118527936530851256433134288233876331106676766 0 11 3 5 0 12,
  .prod 31345971178595586276685589210519766389341000 0 11 3 10 4 12,
  .prod 37208874243758642856016124162910164326518728 0 1 7 5 11 6,
  .prod 206995122260236319061033713448640840311346700 0 2 7 0 4 7,
  .prod 57301452495675927913045043749728021825390936 0 2 7 0 13 7,
  .prod 21990076229980766717920594349185372106763604 0 2 7 4 8 5,
  .prod 4081021791637179204910611634767025232881528 0 2 7 5 13 12,
  .prod 1014711561741579749295270211256810469306384 0 3 7 2 13 12,
  .prod 29309945441033385750958972759164098584011016 0 3 7 10 3 12,
  .prod 29087302406707981761081906615071191289103274 0 8 7 0 13 7,
  .prod 29100122793615051384713714241349011641544516 0 8 7 2 8 9,
  .prod 75762135487447496315708041452397752615953002 0 9 7 0 5 7,
  .prod 9312617527283291471732033908895151733615362 0 9 7 4 10 5,
  .prod 40174808175772149156357830563354466251232816 0 9 7 3 13 10,
  .prod 7637651978981262138231294488090117985180762 0 10 7 1 13 12,
  .prod 26135333164540395413464156895141941438468876 0 10 7 7 13 12,
  .prod 25211145699873849005785498573145110207024576 0 10 7 0 2 7,
  .prod 71327052294331457602147753180680147451306178 0 10 7 0 5 7,
  .prod 28055476264041910355395162219347853126328446 0 2 8 7 13 12,
  .prod 1318110096116775540199404567044570293438678 0 2 8 5 11 6,
  .prod 2955067266152181595398593617319478449482374 0 4 8 7 13 9,
  .prod 5080393137235693607703251063294265438376444 0 4 8 9 12 11,
  .prod 26022044134931132940222273215383195021734478 0 5 8 7 10 9,
  .prod 19786272860831913176422930898344231544108584 0 5 8 2 6 3,
  .prod 11752684152960534690746188812875299812538026 0 7 8 9 0 11,
  .prod 6973889883379191310112476020386167994798698 0 9 8 3 13 10,
  .prod 28631778654940456524596196427924537958433688 0 11 8 0 3 1,
  .prod 21392412846751568803690797439779112894908296 0 11 8 10 6 12,
  .prod 37967694480868537035979560894418715669635358 0 13 8 1 3 8,
  .prod 91565467709761425017939058909729534519515442 0 1 9 11 1 13,
  .prod 25449994414114354360365995627971554261232234 0 4 9 9 0 11,
  .prod 70183118284358244193820789532027644859032780 0 4 9 1 7 2,
  .prod 74560885209664880251922169888904040461031640 0 4 9 10 1 12,
  .prod 9226241984779157535931428624011991411930168 0 6 9 8 2 10,
  .prod 93788397449081108327996206540063563739037616 0 6 9 5 0 12,
  .prod 19909849065364361971533440767685090624983932 0 10 9 3 9 4,
  .prod 107216249527322350078941534268507819845892846 0 11 9 8 9 13,
  .prod 50377022753118063530543813720464402976971240 0 12 9 6 2 13,
  .prod 59216746192143490342898413351799231062713576 0 12 9 4 6 11,
  .prod 38229176828901493203062944170019902391419942 0 1 10 2 7 3,
  .prod 155372673839820934939556848653131301299205744 0 1 10 5 1 12,
  .prod 30664030694412810533488271901813584189831762 0 2 10 5 1 12,
  .prod 3139705033929294094240720348268052600069236 0 4 10 5 8 6,
  .prod 150467915283191373432637700033648699478775502 0 4 10 1 12 8,
  .prod 47274797974138015780012445230565208190572338 0 4 10 8 7 10,
  .prod 85884150927422315181752681143324012787537422 0 4 10 8 0 10,
  .prod 22501065865831270028910894657350371985454930 0 5 10 8 2 13,
  .prod 46588075849934776649432862980154740303366700 0 6 10 11 0 13,
  .prod 128123554874529766259712736676406659490232814 0 8 10 5 8 6,
  .prod 44688148819552694563175508066197055415852922 0 9 10 5 8 6,
  .prod 28237774801003352672707420783564360167743480 0 11 10 7 8 12,
  .prod 46771817992834128631375176724696946329072178 0 11 10 10 0 12,
  .prod 145293634050728892847883156077496587821658096 0 12 10 6 12 13,
  .prod 27032528214094751679687309467645123381726988 0 13 10 2 7 3,
  .prod 1539224360573368163577776366022344485775602 0 13 10 9 5 11,
  .prod 37397069709737812144814212732034566776775108 0 13 10 7 3 9,
  .prod 1684579950240158364913473684766753720154642 0 13 10 3 1 4,
  .prod 2043146115807838711571315596947454158607278 7 2 8 4 0 5,
  .prod 133486078082639374072666590178700020033613916 7 9 8 2 7 3,
  .prod 69802890589604047602784678156824031729443458 7 9 8 6 9 13,
  .prod 54836389334256086352268057863339979717851128 7 10 8 4 8 11,
  .prod 34412435449049817009415239870858975257283744 7 10 8 5 8 6,
  .prod 75361987287771674596508010632716782918567914 7 0 9 7 13 9,
  .prod 107514125892368568171092992937531955963752550 7 0 9 7 10 9,
  .prod 64433486822153842672155846913799354257942162 7 0 9 11 5 13,
  .prod 84571627050767275703567934560183054194754578 7 1 9 7 3 9,
  .prod 3773641459302617505926501901942973584214986 7 1 9 9 3 12,
  .prod 183926736237948979614432352446908940479985592 7 4 9 7 10 9,
  .prod 19686829187955233203822965380728099143949130 7 4 9 7 13 9,
  .prod 17241195293448038561124717478640608948603280 7 4 9 11 10 13,
  .prod 67976715237901423929261438173661245858025284 7 8 9 0 2 7,
  .prod 93373771619903108668805796897909567704788762 7 10 9 7 1 9,
  .prod 129158983267900948920458740599409032610243576 7 11 9 0 5 1,
  .prod 102621712282807149111045352626298080357306840 7 0 10 3 9 4,
  .prod 5499274431187597047062654817628627988461368 7 1 10 7 6 9,
  .prod 46469317786441838609181827977932085754135560 7 4 10 8 0 13,
  .prod 72839385540460219415359596883980485727959012 7 8 10 9 3 11,
  .prod 38562978975354340048868578882530418212556092 7 8 10 3 7 10,
  .prod 113983469341320051374032683188933306754078608 7 11 10 0 8 6,
  .prod 57216223712020282822199567948914563113469652 7 11 10 10 6 12]

-- One representative of each seven-element rotation orbit on pairs.
private def seeds : List Pair :=
  [(0,1),(0,2),(0,3),(7,8),(7,9),(7,10),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(0,13)]

private def block (w : Int) (M : List Pair) :=
  collect (fun a => collect (mon w a) M) seeds

-- A seed contributes twice to each pair under the group. Hence the
-- two blocks evaluate together to 14 Q S (49 Y - 17 S).
private def residual :=
  plus (collect column cert)
    (plus (block (7*den*32) edges) (block (-(7*(den:Int)*17)) rest))

set_option maxHeartbeats 100000000 in
private theorem checked : zero residual = true := by decide +kernel

private def val (x : Nat → Rat) : Poly → Rat
  | .nil => 0
  | .leaf w => w * x 0
  | .fork a b => val (fun i => x (2*i)) a + val (fun i => x (2*i+1)) b

private theorem val_bump (x : Nat → Rat) (w : Int) (p : Poly) :
    val x (bump w p) = val x p + w * x 0 := by
  induction p generalizing x <;> simp_all [bump, val, Rat.intCast_add] <;> grind

private theorem val_plus (x : Nat → Rat) (p q : Poly) :
    val x (plus p q) = val x p + val x q := by
  induction p generalizing x q <;> cases q <;>
    simp_all [plus, val, val_bump, Rat.intCast_add] <;> grind

private theorem val_zero (x : Nat → Rat) (p : Poly) (h : zero p = true) :
    val x p = 0 := by
  induction p generalizing x <;> simp_all [zero, val, Rat.add_zero]

private theorem val_single (x : Nat → Rat) (w : Int) (k n : Nat) (h : k < 2^n) :
    val x (single w k n) = w * x k := by
  induction n generalizing x k with
  | zero => have : k = 0 := by omega
            simp [this, single, val]
  | succ n ih =>
    rw [Nat.pow_succ] at h
    have t : k/2 < 2^n := by omega
    rw [single]
    split <;> simp only [val, ih _ _ t, Rat.add_zero, Rat.zero_add] <;>
      first | rw [show 2*(k/2) = k by omega] | rw [show 2*(k/2)+1 = k by omega]

private def site (i : Nat) : Fin 14 := ⟨i%14, by omega⟩
private def dist (d : Matrix 14) (k : Nat) := d (site (k/16)) (site (k%16))
private theorem key_lt (i j : Nat) : key i j < 256 := by
  unfold key; dsimp; split <;> omega

private theorem dist_key (d : Matrix 14) (hs : ∀ i j, d i j = d j i) (i j : Nat) :
    dist d (key i j) = d (site i) (site j) := by
  have aux (a b : Nat) : dist d (16*(a%14)+b%14) = d (site a) (site b) := by
    unfold dist
    rw [show (16*(a%14)+b%14)/16 = a%14 by omega, show (16*(a%14)+b%14)%16 = b%14 by omega]
    simp [site]
  unfold key; dsimp
  split
  · exact aux i j
  · exact (aux j i).trans (hs _ _)

private def sum {α : Type} (L : List α) (f : α → Rat) : Rat :=
  (L.map f).foldr (· + ·) 0

variable {α β : Type}

private theorem sum_cons (a : α) (L : List α) (f : α → Rat) :
    sum (a::L) f = f a + sum L f := rfl

private theorem sum_nil (f : α → Rat) : sum [] f = 0 := rfl

private theorem sum_perm {L M : List α} (p : L.Perm M) (f : α → Rat) :
    sum L f = sum M f := by
  induction p <;> simp_all only [sum_cons] <;> grind

private theorem sum_map (L : List α) (g : α → β) (f : β → Rat) :
    sum (L.map g) f = sum L (fun a => f (g a)) := by simp [sum, Function.comp_def]

private theorem sum_append (L M : List α) (f : α → Rat) :
    sum (L ++ M) f = sum L f + sum M f := by
  induction L <;> simp_all [sum_cons, sum_nil, Rat.add_assoc, Rat.zero_add]

private theorem sum_flat (L : List α) (g : α → List β) (f : β → Rat) :
    sum (L.flatMap g) f = sum L (fun a => sum (g a) f) := by
  induction L <;> simp_all [sum_append, sum_cons, sum_nil]

private theorem sum_add (L : List α) (f g : α → Rat) :
    sum L f + sum L g = sum L (fun a => f a + g a) := by
  induction L <;> simp_all only [sum_nil, sum_cons] <;> grind

private theorem sum_mul (L : List α) (f : α → Rat) (c : Rat) :
    sum L (fun a => c * f a) = c * sum L f := by
  induction L <;> simp_all [sum_nil, sum_cons, Rat.mul_add]

private theorem sum_right (L : List α) (f : α → Rat) (c : Rat) :
    sum L (fun a => f a * c) = sum L f * c := by
  simp only [Rat.mul_comm _ c, sum_mul]

private theorem sum_exchange (L : List α) (M : List β) (f : α → β → Rat) :
    sum L (fun a => sum M (f a)) = sum M (fun b => sum L (fun a => f a b)) := by
  induction L with
  | nil =>
    simp only [sum_nil]
    induction M with
    | nil => rfl
    | cons a m ih => rw [sum_cons, Rat.zero_add]; exact ih
  | cons a l ih => simp only [sum_cons, ih, sum_add]

private theorem sum_pos (L : List α) (f : α → Rat) (h : ∀ a, 0 ≤ f a) : 0 ≤ sum L f := by
  induction L with
  | nil => exact Rat.le_refl
  | cons a l ih => exact Rat.add_nonneg (h a) ih

private theorem val_collect (x : Nat → Rat) (f : α → Poly) (L : List α) :
    val x (collect f L) = sum L (fun a => val x (f a)) := by
  induction L <;> simp_all [collect, val_plus, val, sum_nil, sum_cons]

/- Group averaging acts on the quadratic monomials themselves. -/
private def comp (g r : G) : G :=
  ⟨(g.val + (if g.val < 7 then r.val else 14-r.val))%7 +
    (if (g.val < 7) = (r.val < 7) then 0 else 7), by split <;> split <;> omega⟩

private theorem composition (g r : G) (i : Nat) :
    site (act g (act r i)) = site (act (comp g r) i) := by
  have h : ∀ g r i : G, site (act g (act r i.val)) = site (act (comp g r) i.val) := by
    decide +kernel
  simpa only [site, act, Nat.mod_mod] using h g r (site i)

private theorem right_perm (r : G) : (group.map (fun g => comp g r)).Perm group :=
  (show ∀ r : G, (group.map (fun g => comp g r)).Perm group by decide +kernel) r

private def pull (d : Matrix 14) (g : G) : Matrix 14 :=
  fun i j => d (site (act g i.val)) (site (act g j.val))

private def price (d : Matrix 14) (g : G) (a : Pair) :=
  d (site (act g a.1)) (site (act g a.2))

-- Evaluate each key as the sum of its fourteen translates, with repetitions.
-- pick and right_perm allow any representative attaining the minimum.
private def orbit (d : Matrix 14) (k : Nat) :=
  sum group fun g => dist (pull d g) (k/256) * dist (pull d g) (k%256)

private theorem dist_image (d : Matrix 14) (hs : ∀ i j, d i j = d j i) (g r : G) (a : Pair) :
    dist (pull d g) (image r a) = price d (comp g r) a := by
  rw [image, dist_key (pull d g) (fun _ _ => hs _ _)]
  unfold pull price
  rw [← composition, ← composition]
  simp only [act, site, Nat.mod_mod]

private theorem pick (a b : Pair) : ∃ g, best a b = rep a b g := by
  unfold best
  generalize group = L
  induction L with
  | nil => exact ⟨0,rfl⟩
  | cons r l ih =>
    obtain ⟨g,h⟩ := ih
    rw [List.foldr_cons, h, Nat.min_def]
    split
    · exact ⟨r,rfl⟩
    · exact ⟨g,rfl⟩

private theorem val_mon (d : Matrix 14) (hs : ∀ i j, d i j = d j i)
    (w : Int) (a b : Pair) :
    val (orbit d) (mon w a b) = sum group (fun g => w * (price d g a * price d g b)) := by
  obtain ⟨r,h⟩ := pick a b
  have ha : image r a < 256 := key_lt _ _
  have hb : image r b < 256 := key_lt _ _
  rw [mon, h, rep, code, sum_mul, ← sum_perm (right_perm r), sum_map]
  split <;> rw [val_single _ _ _ _ (by omega)] <;> unfold orbit
  · rw [show (256*image r a+image r b)/256 = image r a by omega,
        show (256*image r a+image r b)%256 = image r b by omega]
    simp only [dist_image d hs]
  · rw [show (256*image r b+image r a)/256 = image r b by omega,
        show (256*image r b+image r a)%256 = image r a by omega]
    simp only [dist_image d hs, Rat.mul_comm (price d _ b)]

private theorem slack {a b : Rat} (h : a ≤ b) : 0 ≤ b-a := by grind

private theorem col_pos (d : Matrix 14) (hs : ∀ i j, d i j = d j i)
    (ht : ∀ i j k, d i k ≤ d i j + d j k) (hf : Four d) (t : Term) :
    0 ≤ val (orbit d) (column t) := by
  cases t with
  | four w i j k l =>
    simp only [column, val_plus, val_mon d hs, sum_add, price, Rat.intCast_neg,
      Rat.intCast_natCast, Rat.intCast_mul, Rat.intCast_ofNat]
    apply sum_pos
    intro g
    have h := hf (site (act g i)) (site (act g j)) (site (act g k)) (site (act g l))
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := w)) (slack h)
    grind
  | prod w i j k a b c =>
    simp only [column, prodP, val_plus, val_mon d hs, sum_add, price,
      Rat.intCast_neg, Rat.intCast_natCast]
    apply sum_pos
    intro g
    have tri (u v z : Nat) := slack (ht (site (act g u)) (site (act g v)) (site (act g z)))
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := w)) (Rat.mul_nonneg (tri i j k) (tri a b c))
    grind

private def lengthSum (d : Matrix 14) (L : List Pair) :=
  sum L fun a => d (site a.1) (site a.2)

/-- Edges are outer step one, inner step two and the seven spokes. -/
def gp72 (d : Matrix 14) := lengthSum d edges
def allPairs (d : Matrix 14) := gp72 d + lengthSum d rest

private def keys (L : List Pair) := L.map (fun a => key a.1 a.2)

private theorem length_keys (d : Matrix 14) (hs : ∀ i j, d i j = d j i) (L : List Pair) :
    sum (keys L) (dist d) = lengthSum d L := by
  simp only [keys, sum_map, dist_key d hs, lengthSum]

private theorem fixed (d : Matrix 14) (hs : ∀ i j, d i j = d j i) (g : G) (L : List Pair)
    (p : (L.map (image g)).Perm (keys L)) : sum L (price d g) = lengthSum d L := by
  have h := sum_perm p (dist d)
  rw [sum_map, length_keys d hs] at h
  unfold price
  simpa only [image, dist_key d hs] using h

private theorem rotations (d : Matrix 14) (hs : ∀ i j, d i j = d j i) :
    sum group (fun g => sum seeds (price d g)) = 2 * allPairs d := by
  have p : (group.flatMap (fun g => seeds.map (image g))).Perm
      (keys (edges ++ rest) ++ keys (edges ++ rest)) := by decide +kernel
  have h := sum_perm p (dist d)
  simp only [sum_flat, sum_map, image, dist_key d hs, sum_append, length_keys d hs,
    lengthSum] at h
  unfold allPairs gp72 lengthSum price
  rw [h]; grind

private theorem val_block (d : Matrix 14) (hs : ∀ i j, d i j = d j i) (w : Int) (L : List Pair)
    (p : ∀ g : G, (L.map (image g)).Perm (keys L)) :
    val (orbit d) (block w L) = w * (2 * allPairs d) * lengthSum d L := by
  simp only [block, val_collect, val_mon d hs]
  have e (a : Pair) : sum L (fun b => sum group (fun g => w * (price d g a * price d g b))) =
      sum group (fun g => w * price d g a * lengthSum d L) := by
    rw [sum_exchange L group (fun b g => w * (price d g a * price d g b))]
    simp only [sum_mul, fixed d hs _ L (p _), Rat.mul_assoc]
  simp only [e]
  rw [sum_exchange seeds group (fun a g => w * price d g a * lengthSum d L)]
  simp only [sum_right, sum_mul, rotations d hs]

private theorem edge_perm : ∀ g : G, (edges.map (image g)).Perm (keys edges) := by decide +kernel
private theorem rest_perm : ∀ g : G, (rest.map (image g)).Perm (keys rest) := by decide +kernel

/-- The homogeneous bound uses no mass test. -/
theorem gp72_homogeneous_bound (d : Matrix 14) (hs : ∀ i j, d i j = d j i)
    (hn : ∀ i j, 0 ≤ d i j) (ht : ∀ i j k, d i k ≤ d i j + d j k)
    (hf : Four d) : 49 * gp72 d ≤ 17 * allPairs d := by
  have h := val_zero (orbit d) residual checked
  rw [residual, val_plus, val_plus, val_block d hs _ edges edge_perm,
    val_block d hs _ rest rest_perm, val_collect] at h
  have pos := sum_pos cert _ (col_pos d hs ht hf)
  have he : 0 ≤ gp72 d := sum_pos edges _ (fun _ => hn _ _)
  have hr : 0 ≤ lengthSum d rest := sum_pos rest _ (fun _ => hn _ _)
  simp only [Rat.intCast_neg, Rat.intCast_mul, Rat.intCast_natCast,
    Rat.natCast_ofNat, Rat.intCast_ofNat, den] at h
  change 0 ≤ lengthSum d edges at he
  unfold allPairs gp72 at *
  by_cases hp : 0 < lengthSum d edges + lengthSum d rest
  · apply Rat.le_of_mul_le_mul_left _ hp
    grind
  · grind

variable {n : Nat}

private theorem sum_total (x : Fin n → Rat) : sum (List.finRange n) x = total x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.finRange_succ, sum_cons, sum_map, ih, total]

theorem allPairs_eq_clique (d : Matrix 14) (hs : ∀ i j, d i j = d j i)
    (hz : ∀ i, d i i = 0) : allPairs d = clique d := by
  have h : (group.flatMap (fun i => group.map (fun j => key i.val j.val))).Perm
      (keys (edges ++ rest) ++ keys (edges ++ rest) ++ group.map (fun i => key i.val i.val)) := by
    decide +kernel
  have e := sum_perm h (dist d)
  have sid (i : G) : site i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have z : sum group (fun _ => 0) = 0 := by decide +kernel
  simp only [sum_flat, sum_map, dist_key d hs, sid, hz, z, sum_append, length_keys d hs] at e
  have a : lengthSum d (edges ++ rest) = allPairs d := sum_append edges rest _
  rw [a] at e
  simp only [group, sum_total] at e
  simp only [clique, energy, Rat.one_mul, Rat.mul_one]
  grind

/-- The upper half of exactness. See gp72_cut_witness for attainment. -/
theorem gp72_cat0_exact_17 (P : CAT0CoposMetric 14) : gp72 P.d ≤ 17 := by
  have h := gp72_homogeneous_bound P.d P.symm P.nonneg P.tri P.four
  rw [allPairs_eq_clique _ P.symm P.hollow] at h
  have u := clique_upper P.toCoposMetric
  grind

def shore (i : G) : Rat := if [0,2,3,5,7,8,11].contains i.val then 1 else -1

private theorem scale (c : Rat) (x : Fin n → Rat) :
    total (fun i => c * x i) = c * total x := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, total, ih]; grind

private theorem subT (x y : Fin n → Rat) :
    total (fun i => x i - y i) = total x - total y := by
  induction n with
  | zero => simp [total]; grind
  | succ n ih => rw [total, total, total, ih]; grind

private theorem cut_mass (s x : Fin n → Rat) : 2 * energy (splitD s) x ≤ (total x)^2 := by
  let v := fun i => s i * x i
  have e (i j : Fin n) : splitD s i j*x j = (1/2)*x j - (s i/2)*v j := by
    unfold splitD v; grind
  have a (i : Fin n) : x i * (1/2 * total x - s i/2 * total v) =
      (total x/2)*x i - (total v/2)*v i := by unfold v; grind
  simp only [energy, e, subT, scale, a]
  have : 0 ≤ (total v)^2 := OrderedRing.sq_nonneg
  grind

private theorem binary (i : G) : shore i = 1 ∨ shore i = -1 := by unfold shore; split <;> simp

theorem gp72_cut_witness : ∃ P : CAT0CoposMetric 14,
    P.d = splitD shore ∧ gp72 P.d = 17 ∧ allPairs P.d = 49 := by
  refine ⟨{ d := splitD shore
            symm := by intros; unfold splitD; grind
            hollow := ?_
            nonneg := ?_
            tri := ?_
            mass := fun x _ => cut_mass shore x
            four := ?_ }, rfl, ?_, ?_⟩
  · intro i; unfold splitD; rcases binary i with h|h <;> rw [h] <;> decide +kernel
  · intro i j; unfold splitD
    rcases binary i with h|h <;> rcases binary j with k|k <;> rw [h,k] <;> decide +kernel
  · intro i j k; unfold splitD
    rcases binary i with a|a <;> rcases binary j with b|b <;>
      rcases binary k with c|c <;> rw [a,b,c] <;> decide +kernel
  · intro i j k l; unfold splitD
    rcases binary i with a|a <;> rcases binary j with b|b <;>
      rcases binary k with c|c <;> rcases binary l with e|e <;> rw [a,b,c,e] <;> decide +kernel
  · change gp72 (splitD shore) = 17
    decide +kernel
  · change allPairs (splitD shore) = 49
    decide +kernel

/-! ## Polarization of the Chapter XL cubic -/
structure ThreeGraph (n : Nat) where
  edge : Fin n → Fin n → Fin n → Bool
  simple : ∀ i j k, edge i j k → i ≠ j ∧ i ≠ k ∧ j ≠ k
  flip : ∀ i j k, edge i j k = edge j i k
  cycle : ∀ i j k, edge i j k = edge j k i

def Free (H : ThreeGraph n) := ∀ i j k l,
  ¬(H.edge i j k ∧ H.edge i j l ∧ H.edge i k l ∧ H.edge j k l)

def padded (H : ThreeGraph n) : Tensor3 n := fun i j k =>
  if i = j ∧ j = k then 0 else if i = j ∨ j = k ∨ i = k then 1/2
  else if H.edge i j k then 1 else 0

/-- Coefficient per ordering. Multiplication by the multinomial coefficient
gives the ordinary commutative coefficient. -/
def polarized (W : Tensor3 n) (i j k l : Fin n) :=
  3 - W i j k - W i j l - W i k l - W j k l

def avg (x : Fin n → Rat) (f : Fin n → Rat) := total fun i => x i * f i

private theorem avg_sub (x f g : Fin n → Rat) :
    avg x (fun i => f i - g i) = avg x f - avg x g := by
  have e (i : Fin n) : x i * (f i - g i) = x i * f i - x i * g i := by grind
  simp only [avg, e, subT]

private theorem avg_mul (x f : Fin n → Rat) (c : Rat) :
    avg x (fun i => c * f i) = c * avg x f := by
  have e (i : Fin n) : x i * (c*f i) = c * (x i*f i) := by grind
  simp only [avg, e, scale]

private theorem avg_const (x : Fin n → Rat) (c : Rat) :
    avg x (fun _ => c) = total x * c := by
  simp only [avg, Rat.mul_comm _ c, scale]

private theorem cubic_avg (W : Tensor3 n) (x : Fin n → Rat) :
    avg x (fun i => avg x (fun j => avg x (W i j))) = cubic W x := by
  unfold avg cubic
  simp only [Rat.mul_comm (W _ _ _) (x _)]

theorem quartic_expansion (W : Tensor3 n) (x : Fin n → Rat) :
    avg x (fun i => avg x (fun j => avg x (fun k => avg x (polarized W i j k)))) =
    4 * total x * (3*(total x)^3/4 - cubic W x) := by
  unfold polarized
  simp only [avg_sub, avg_const, avg_mul, cubic_avg]
  grind

private theorem pad_le (H : ThreeGraph n) (i j k : Fin n) : padded H i j k ≤ 1 := by
  unfold padded; split <;> try split <;> try split
  all_goals decide +kernel

theorem polarized_free_iff (H : ThreeGraph n) :
    (∀ i j k l, 0 ≤ polarized (padded H) i j k l) ↔ Free H := by
  constructor
  · intro h i j k l e
    obtain ⟨a,b,c,d⟩ := e
    have full (p q r : Fin n) (t : H.edge p q r) : padded H p q r = 1 := by
      obtain ⟨u,v,w⟩ := H.simple p q r t
      simp [padded, u, v, w, t]
    have := h i j k l
    rw [polarized, full _ _ _ a, full _ _ _ b, full _ _ _ c, full _ _ _ d] at this
    grind
  · intro h i j k l
    have left (p q : Fin n) : padded H p p q ≤ 1/2 := by unfold padded; grind
    have mid (p q : Fin n) : padded H p q p ≤ 1/2 := by unfold padded; grind
    have right (p q : Fin n) : padded H p q q ≤ 1/2 := by unfold padded; grind
    have a := pad_le H i j k
    have b := pad_le H i j l
    have c := pad_le H i k l
    have d := pad_le H j k l
    unfold polarized
    by_cases ij : i = j
    · subst j; have := left i k; have := left i l; grind
    by_cases ik : i = k
    · subst k; have := mid i j; have := left i l; grind
    by_cases il : i = l
    · subst l; have := mid i j; have := mid i k; grind
    by_cases jk : j = k
    · subst k; have := right i j; have := left j l; grind
    by_cases jl : j = l
    · subst l; have := right i j; have := mid j k; grind
    by_cases kl : k = l
    · subst l; have := right i k; have := right j k; grind
    have := h i j k l
    simp only [padded, ij, ik, il, jk, jl, kl]
    grind

/-- Number of orderings of the multiset, in partition order 4,31,22,211,1111. -/
def multiplicity (i j k l : Fin n) : Rat :=
  if i = j ∧ j = k ∧ k = l then 1
  else if (i = j ∧ j = k) ∨ (i = j ∧ j = l) ∨ (i = k ∧ k = l) ∨ (j = k ∧ k = l) then 4
  else if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then 6
  else if i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l then 12
  else 24

def quarticCoeff (W : Tensor3 n) (i j k l : Fin n) :=
  multiplicity i j k l * polarized W i j k l

theorem quartic_tetrahedron_free_iff (H : ThreeGraph n) :
    (∀ i j k l, 0 ≤ quarticCoeff (padded H) i j k l) ↔ Free H := by
  have pos (i j k l : Fin n) : 0 < multiplicity i j k l := by
    unfold multiplicity
    repeat' first | (solve | decide +kernel) | split
  rw [← polarized_free_iff]
  constructor
  · intro h i j k l
    apply Rat.le_of_mul_le_mul_left _ (pos i j k l)
    rw [Rat.mul_zero]; exact h i j k l
  · intro h i j k l
    exact Rat.mul_nonneg (Rat.le_of_lt (pos i j k l)) (h i j k l)

/-! ## The two order-five squares

A row is the root triple followed by the three pairs of bits for each
extension, in the order ab, ac, bc. The ten rows choose unordered roots.
Swapping extensions doubles the count. Of the six root orders, two give
each choice of the distinguished vertex in the edge-root difference.
-/
def hosts5 : List Nat := [0,1,3,7,11,12,13,15,30,31,63,76,77,86,87,94,116,117,119,222,236,237,254]

private def bit (h i : Nat) : Int := Int.ofNat ((h >>> i) % 2)

def free5 (h : Nat) : Bool :=
  [75,149,294,568,960].all fun f => h &&& f != f

private def flags5 : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) := [
  (0, 1, 3, 6, 2, 4, 7),
  (1, 0, 3, 6, 2, 5, 8),
  (2, 0, 4, 7, 1, 5, 8),
  (3, 0, 1, 6, 4, 5, 9),
  (4, 0, 2, 7, 3, 5, 9),
  (5, 1, 2, 8, 3, 4, 9),
  (6, 0, 1, 3, 7, 8, 9),
  (7, 0, 2, 4, 6, 8, 9),
  (8, 1, 2, 5, 6, 7, 9),
  (9, 3, 4, 5, 6, 7, 8)]

-- In binary order this is (1,-1,-1,-1,1,1,1,-1).
private def nonedge (x y z : Int) : Int :=
  if z = 0 then (if x+y = 0 then 1 else -1) else (if x+y = 2 then -1 else 1)

private def pairProduct (r x y z u v w : Int) : Int :=
  if r = 0 then nonedge x y z * nonedge u v w else (y-z)*(v-w)

def product5 (h : Nat) : Int :=
  (flags5.map fun (r,a,b,c,d,e,f) =>
    let x := bit h a
    let y := bit h b
    let z := bit h c
    let u := bit h d
    let v := bit h e
    let w := bit h f
    let p := pairProduct (bit h r)
    2 * (p x y z u v w + p x z y u w v + p y x z v u w +
         p y z x v w u + p z x y w u v + p z y x w v u)).sum

def edgeCount5 (h : Nat) : Int := ((List.range 10).map (bit h)).sum

/-- Multiply the corrected density by 200. The two flag weights are 3/5 each. -/
def corrected5 (h : Nat) := 20 * edgeCount5 h + product5 h

theorem order5_slack_identity :
    hosts5.map (fun h => 120 - corrected5 h) =
      [0,88,64,0,48,112,60,24,16,0,0,88,32,72,4,40,88,40,0,0,60,32,0] := by
  decide +kernel

theorem turan34_order5_three_fifths :
    hosts5.length = 23 ∧
    (∀ h ∈ hosts5, free5 h = true ∧ corrected5 h ≤ 120) ∧
    (∃ h ∈ hosts5, corrected5 h = 120) ∧
    (∀ h : Fin 1024, free5 h.val = true → corrected5 h.val ≤ 120) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · have t : hosts5.all (fun h => free5 h && decide (corrected5 h ≤ 120)) = true := by
      decide +kernel
    simpa only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] using t
  · exact ⟨0, by decide +kernel, by decide +kernel⟩
  · decide +kernel

/-! ## Three opposite pairs in the Fano link argument -/
private def members (a : Nat) := (List.range 4).filter fun i => a.testBit i

def transversal (a b c : Nat) :=
  (members a).any fun i => (members b).any fun j =>
    i != j && (members c).any fun k => k != i && k != j

def incidenceCap (a b c : Nat) :=
  12 + (members a).length + (members b).length + (members c).length

theorem fano_transversal_cap_20 :
    (∀ a b c : Fin 16, transversal a.val b.val c.val = false →
      incidenceCap a.val b.val c.val ≤ 20) ∧
    (transversal 15 15 0 = false ∧ incidenceCap 15 15 0 = 20) := by decide +kernel

/-! ## Transfer from finite flag rows to arbitrary rational masses

The rules below describe the algebra of a flag proof. A square has two
equally long disjoint lists of positions. Their *values* may coincide.
Prepending roots conditions both copies on the same ordered tuple.
Adjacent exchanges generate all symmetrizations of the row. -/
def swapHead {α : Type} : List α → List α
  | a::b::l => b::a::l
  | l => l

abbrev Test (n : Nat) := List (Fin n) → Rat

inductive FlagPositive : Nat → Test n → Prop where
  | slack {k} (f : Test n) (h : ∀ l, l.length = k → 0 ≤ f l) : FlagPositive k f
  | add {k f g} : FlagPositive k f → FlagPositive k g → FlagPositive k (fun l => f l + g l)
  | scale {k f} (w : Rat) : 0 ≤ w → FlagPositive k f → FlagPositive k (fun l => w * f l)
  | root {k} (f : Test n) : (∀ i, FlagPositive k (fun l => f (i::l))) → FlagPositive (k+1) f
  | square (k : Nat) (f : Test n) :
      FlagPositive (k+k) (fun l => f (l.take k) * f (l.drop k))
  | exchange (k : Nat) (f : Test n) : FlagPositive (k+2) (fun l => f l - f (swapHead l))

private def draws (x : Fin n → Rat) : Nat → Test n → Rat
  | 0, f => f []
  | k+1, f => avg x fun i => draws x k fun l => f (i::l)

private theorem avg_add (x f g : Fin n → Rat) :
    avg x (fun i => f i + g i) = avg x f + avg x g := by
  have addT (m : Nat) (a b : Fin m → Rat) :
      total (fun i => a i + b i) = total a + total b := by
    induction m with
    | zero => simp [total]; grind
    | succ m ih => rw [total, total, total, ih]; grind
  simp only [avg, Rat.mul_add, addT]

private theorem avg_swap (x : Fin n → Rat) (f : Fin n → Fin n → Rat) :
    avg x (fun i => avg x (f i)) = avg x (fun j => avg x (fun i => f i j)) := by
  have swap (m : Nat) (a : Fin m → Fin n → Rat) :
      total (fun i => avg x (a i)) = avg x (fun j => total (fun i => a i j)) := by
    induction m with
    | zero => simp [total, avg_const]
    | succ m ih =>
      rw [total, ih]
      conv => rhs; arg 2; ext; rw [total]
      rw [avg_add]
  simp only [avg] -- expose the outer weights
  have h := swap n (fun i j => x i * f i j)
  simp only [avg_mul] at h
  exact h

private theorem avg_nonneg {x f : Fin n → Rat} (hx : ∀ i, 0 ≤ x i) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ avg x f := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    unfold avg; rw [total]
    exact Rat.add_nonneg (Rat.mul_nonneg (hx 0) (hf 0))
      (ih (x := fun i => x i.succ) (f := fun i => f i.succ)
        (fun i => hx _) (fun i => hf _))

private theorem draws_mul (x : Fin n → Rat) (k : Nat) (f : Test n) (c : Rat) :
    draws x k (fun l => c * f l) = c * draws x k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => simp only [draws, ih, avg_mul]

private theorem independent (x : Fin n → Rat) (k m : Nat) (f g : Test n) :
    draws x (k+m) (fun l => f (l.take k) * g (l.drop k)) =
      draws x k f * draws x m g := by
  induction k generalizing f with
  | zero => simp only [Nat.zero_add, List.take_zero, List.drop_zero, draws_mul, draws]
  | succ k ih =>
    rw [Nat.succ_add, draws, draws]
    simp only [List.take_succ_cons, List.drop_succ_cons]
    have e (i : Fin n) := ih (fun l => f (i::l))
    simp only [e, Rat.mul_comm _ (draws x m g), avg_mul]

theorem flag_sound {k : Nat} {f : Test n} (x : Fin n → Rat) (hx : ∀ i, 0 ≤ x i)
    (h : FlagPositive k f) : 0 ≤ draws x k f := by
  induction h with
  | slack f h =>
    rename_i k
    induction k generalizing f with
    | zero => exact h [] rfl
    | succ k ih =>
      rw [draws]
      exact avg_nonneg hx fun i => ih _ (fun l hl => h (i::l) (by simp [hl]))
  | add _ _ a b =>
    rename_i k f g
    have add (m : Nat) (u v : Test n) :
        draws x m (fun l => u l + v l) = draws x m u + draws x m v := by
      induction m generalizing u v with
      | zero => rfl
      | succ m ih => simp only [draws, ih, avg_add]
    rw [add]; exact Rat.add_nonneg a b
  | scale w hw _ a => rw [draws_mul]; exact Rat.mul_nonneg hw a
  | root _ _ ih => rw [draws]; exact avg_nonneg hx ih
  | square k f =>
    rw [independent]
    have : 0 ≤ (draws x k f)^2 := OrderedRing.sq_nonneg
    grind
  | exchange k f =>
    have sub (m : Nat) (u v : Test n) :
        draws x m (fun l => u l - v l) = draws x m u - draws x m v := by
      induction m generalizing u v with
      | zero => rfl
      | succ m ih => simp only [draws, ih, avg_sub]
    rw [sub]
    simp only [draws, swapHead]
    rw [avg_swap x (fun i j => draws x k fun l => f (i::j::l))]
    grind

def indicator (H : ThreeGraph n) : Tensor3 n := fun i j k =>
  if H.edge i j k then 1 else 0

def increasing (H : ThreeGraph n) : Tensor3 n := fun i j k =>
  if i < j ∧ j < k then indicator H i j k else 0

/-- One copy of each unordered edge, with the product of its three masses. -/
def edgeMass (H : ThreeGraph n) (x : Fin n → Rat) := cubic (increasing H) x

private theorem symmetrize (x : Fin n → Rat) (f : Tensor3 n) :
    cubic (fun i j k => f i j k + f j i k + f i k j + f k i j + f j k i + f k j i) x =
      6 * cubic f x := by
  let M := fun g : Tensor3 n => avg x (fun i => avg x (fun j => avg x (g i j)))
  have a (g : Tensor3 n) : M g = M (fun i j k => g j i k) := by
    exact avg_swap x (fun i j => avg x (g i j))
  have b (g : Tensor3 n) : M g = M (fun i j k => g i k j) := by
    unfold M; apply congrArg (avg x); funext i
    exact avg_swap x (g i)
  have h₁ := a f
  have h₂ := b f
  have h₃ := a (fun i j k => f i k j)
  have h₄ := b (fun i j k => f j i k)
  have h₅ := a (fun i j k => f k i j)
  unfold M at *
  simp only [← cubic_avg, avg_add]
  grind

theorem distinct_only (H : ThreeGraph n) (x : Fin n → Rat) :
    cubic (indicator H) x = 6 * edgeMass H x := by
  unfold edgeMass
  rw [← symmetrize]
  apply congrArg (fun W => cubic W x)
  funext i j k
  have p := H.simple i j k
  have a := H.flip i j k
  have b := H.cycle i j k
  have c := H.cycle j k i
  have d := H.flip j k i
  have e := H.flip k i j
  unfold increasing indicator
  simp only [← a, ← d, ← e, ← c, ← b]
  by_cases t : H.edge i j k
  · obtain ⟨u,v,w⟩ := p t
    simp only [t, ite_true]
    repeat' first | omega | (solve | decide +kernel) | split
  · simp [t, Rat.add_zero]

def rowGap (b : Rat) (H : ThreeGraph n) : Test n
  | i::j::k::_ => b - indicator H i j k
  | _ => 0

private theorem mass_cases (x : Fin n → Rat) (hx : ∀ i, 0 ≤ x i) :
    0 < total x ∨ ∀ i, x i = 0 := by
  induction n with
  | zero => exact .inr (fun i => Fin.elim0 i)
  | succ n ih =>
    have a := hx 0
    rw [total]
    rcases ih (fun i => x i.succ) (fun _ => hx _) with b|b
    · left; grind
    · have z (m : Nat) : total (n := m) (fun _ => 0) = 0 := by
        induction m with
        | zero => rfl
        | succ m ih => rw [total, ih, Rat.add_zero]
      rw [funext b,z,Rat.add_zero]
      by_cases h : 0 < x 0
      · exact .inl h
      · right; intro i; cases i using Fin.cases
        · grind
        · exact b _

/-- The row certificate is the input. Repeated samples are allowed because
a copy of a pair-covering forbidden graph projects injectively. -/
theorem distinct_only_cubic_transfer (H : ThreeGraph n) (x : Fin n → Rat)
    (hx : ∀ i, 0 ≤ x i) (b : Rat) (k : Nat)
    (rows : FlagPositive (k+3) (rowGap b H)) :
    6 * edgeMass H x ≤ b * (total x)^3 := by
  rw [← distinct_only]
  rcases mass_cases x hx with hp|hz
  · have h := flag_sound x hx rows
    have const (m : Nat) (c : Rat) : draws x m (fun _ => c) = (total x)^m * c := by
      induction m with
      | zero => simp [draws]
      | succ m ih => rw [draws]; simp only [ih, avg_const, Rat.pow_succ]; grind
    have e (i j l : Fin n) :
        draws x k (fun t => rowGap b H (i::j::l::t)) =
          (total x)^k * (b - indicator H i j l) := const _ _
    simp only [draws, e, avg_mul, avg_sub, avg_const, cubic_avg] at h
    have pos (m : Nat) : 0 < (total x)^m := by
      induction m with
      | zero => simp; decide
      | succ m ih => rw [Rat.pow_succ]; exact Rat.mul_pos ih hp
    apply Rat.le_of_mul_le_mul_left _ (pos k)
    grind
  · have z (m : Nat) : total (n := m) (fun _ => 0) = 0 := by
      induction m with
      | zero => rfl
      | succ m ih => rw [total, ih, Rat.add_zero]
    rw [funext hz]
    simp only [cubic, Rat.zero_mul, z]
    grind

/-! ## Kraken 1's complement duality

A codimension-three family is represented without multiplicities by
the triples it omits. The certificate premise is precisely where the
independent order-six computation enters. -/
def omitTriple (i j k : Fin n) : Fin n → Prop := fun x => x ≠ i ∧ x ≠ j ∧ x ≠ k

def SunflowerFree (F : (Fin n → Prop) → Prop) := ∀ A B C D, F A → F B → F C → F D →
  A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D →
  (∀ x, (A x ∧ B x ↔ A x ∧ C x) ∧ (A x ∧ B x ↔ A x ∧ D x) ∧
    (A x ∧ B x ↔ B x ∧ C x) ∧ (A x ∧ B x ↔ B x ∧ D x) ∧
    (A x ∧ B x ↔ C x ∧ D x)) → False

def Complements (H : ThreeGraph n) (F : (Fin n → Prop) → Prop) :=
  ∀ i j k, H.edge i j k = true ↔ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ F (omitTriple i j k)

theorem complement_free (H : ThreeGraph n) (F : (Fin n → Prop) → Prop)
    (hc : Complements H F) (hf : SunflowerFree F) : Free H := by
  intro i j k l t
  unfold Complements at hc
  simp only [hc] at t
  obtain ⟨⟨ij,ik,jk,a⟩,⟨_,il,jl,b⟩,⟨_,_,kl,c⟩,⟨_,_,_,d⟩⟩ := t
  apply hf _ _ _ _ a b c d
  · intro e; have := congrFun e l; unfold omitTriple at this; grind
  · intro e; have := congrFun e l; unfold omitTriple at this; grind
  · intro e; have := congrFun e l; unfold omitTriple at this; grind
  · intro e; have := congrFun e k; unfold omitTriple at this; grind
  · intro e; have := congrFun e k; unfold omitTriple at this; grind
  · intro e; have := congrFun e j; unfold omitTriple at this; grind
  · intro x; unfold omitTriple; grind

def order6Bound : Rat := 84250216666513420937047 / 150000000000000000000000

def TetraRows (n : Nat) (b : Rat) :=
  ∀ H : ThreeGraph n, Free H → FlagPositive 6 (rowGap b H)

theorem tetra_cubic_transfer (b : Rat) (rows : TetraRows n b) (H : ThreeGraph n)
    (hf : Free H) (x : Fin n → Rat) (hx : ∀ i, 0 ≤ x i) :
    6 * edgeMass H x ≤ b * (total x)^3 :=
  distinct_only_cubic_transfer H x hx b 3 (rows H hf)

theorem sunflower_complement_transfer (rows : TetraRows n order6Bound)
    (H : ThreeGraph n) (F : (Fin n → Prop) → Prop) (hc : Complements H F)
    (hf : SunflowerFree F) :
    6 * edgeMass H (fun _ => 1) ≤ order6Bound * (n : Rat)^3 ∧
    order6Bound < 561669/1000000 := by
  have h := tetra_cubic_transfer _ rows H (complement_free H F hc hf) (fun _ => 1)
    (fun _ => by decide)
  have t (m : Nat) : total (n := m) (fun _ => 1) = (m : Rat) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [total, ih, Rat.natCast_add]; grind
  rw [t] at h
  exact ⟨h, by decide +kernel⟩

/-- A finite cutoff avoids taking a limit in the rational kernel. -/
theorem sunflower_density (rows : TetraRows n order6Bound)
    (H : ThreeGraph n) (F : (Fin n → Prop) → Prop) (hc : Complements H F)
    (hf : SunflowerFree F) (hn : 2000000 ≤ (n : Rat)) :
    6 * edgeMass H (fun _ => 1) < 561669/1000000 * (n : Rat) * ((n : Rat)-1) * ((n : Rat)-2) := by
  have h := (sunflower_complement_transfer rows H F hc hf).1
  unfold order6Bound at h
  have hp : 0 < (n : Rat) := by grind
  have hp2 := Rat.mul_pos hp hp
  have t := Rat.mul_nonneg (show 0 ≤ (n : Rat) - 2000000 by grind)
    (show 0 ≤ (n : Rat) * n by grind)
  grind

theorem padded_copositive (H : ThreeGraph n) (hf : Free H)
    (x : Fin n → Rat) (hx : ∀ i, 0 ≤ x i) :
    cubic (padded H) x ≤ 3*(total x)^3/4 := by
  rcases mass_cases x hx with hp|hz
  · have h := (polarized_free_iff H).mpr hf
    have a := avg_nonneg hx fun i => avg_nonneg hx fun j =>
      avg_nonneg hx fun k => avg_nonneg hx (h i j k)
    rw [quartic_expansion] at a
    apply Rat.le_of_mul_le_mul_left _ hp
    grind
  · have z (m : Nat) : total (n := m) (fun _ => 0) = 0 := by
      induction m with
      | zero => rfl
      | succ m ih => rw [total, ih, Rat.add_zero]
    rw [funext hz]
    simp only [cubic, Rat.zero_mul, z]
    grind

end ATG.Geometry.HypergraphTuranSOS
