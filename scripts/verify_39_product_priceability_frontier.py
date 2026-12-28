#!/usr/bin/env python3
"""Chapter XXXVIII. Exact LPs, certificates and geometric checks. Standard library only.

Rows are (sparse coefficients, RHS), with >= orientation. Three RHS coordinates
mean 1, sqrt(2), sqrt(5), or R, L1, L2 for the hexagon. No numerical solver
or floating point arithmetic is used by this verifier.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import isqrt, lcm

ZERO = (0, 0, 0)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def nonnegative(v):
    """Outward integer bounds. The three radicals are linearly independent."""
    a, b, c = v
    if b == c == 0:
        return a >= 0
    m = 10**30
    lo = (a*m + b*(isqrt(2*m*m) + (b < 0)) + c*(isqrt(5*m*m) + (c < 0)))
    assert lo > 0 or lo + abs(b) + abs(c) < 0, v
    return lo > 0


def collect(terms):
    row = Counter()
    for i, t in terms:
        row[i] += t
    return tuple(sorted((i, t) for i, t in row.items() if t))


def check(rows, x, y, cost, positive, sign):
    """Primal feasibility and exact weak-duality equality for a minimum."""
    n = len(x)
    denom = lcm(*(Q(t).denominator for r in x for t in r))
    X = [tuple(int(denom*t) for t in r) for r in x]
    if positive:
        assert all(map(sign, X))
    dual = [0]*n
    rhs = [0]*3
    for h, (r, b) in enumerate(rows):
        v = [-denom*z for z in b]
        for i, t in r:
            for k in range(3):
                v[k] += t*X[i][k]
        assert sign(v), (h, r, v)
        w = y.get(h, 0)
        assert w >= 0
        if w:
            for i, t in r:
                dual[i] += w*t
            for k in range(3):
                rhs[k] += w*b[k]
    for i in range(n):
        assert dual[i] <= cost[i] if positive else dual[i] == cost[i]
    value = tuple(sum(t*x[i][k] for i, t in cost.items()) for k in range(3))
    assert sign([a-b for a, b in zip(value, rhs)])
    assert sign([b-a for a, b in zip(value, rhs)])
    return value


def recover(rows, ids, cost):
    """Solve the basic equations and their transpose by sparse elimination."""
    n = len(ids)
    assert len(set(ids)) == n
    d = {i: dict(rows[i][0]) for i in ids}
    rhs = {i: list(rows[i][1]) for i in ids}
    into = [set() for _ in range(n)]
    for i, r in d.items():
        for j in r:
            into[j].add(i)
    tape = []
    while d:
        i = min(d, key=lambda h: len(d[h]))
        row = d.pop(i)
        j = min(row, key=lambda k: len(into[k]))
        for k in row:
            into[k].remove(i)
        a = row.pop(j)
        rec = []
        for h in sorted(into[j]):
            r = d[h]
            p = Q(r.pop(j), a)
            rec.append((h, p))
            for k, v in row.items():
                z = r.get(k, 0) - p*v
                if z:
                    r[k] = z
                    into[k].add(h)
                elif k in r:
                    del r[k]
                    into[k].remove(h)
            for k in range(3):
                rhs[h][k] -= p*rhs[i][k]
        tape.append((i, j, a, row, rec))
    c, y, x = cost.copy(), {}, [None]*n
    for i, j, a, row, _ in tape:
        y[i] = Q(c[j], a)
        for k, v in row.items():
            c[k] -= y[i]*v
    for i, j, a, row, rec in reversed(tape):
        y[i] -= sum(y[h]*p for h, p in rec)
        x[j] = tuple(Q(rhs[i][k] - sum(v*x[l][k] for l, v in row.items()), a)
                     for k in range(3))
    return x, y


def grid(a, b):
    """Close under marked midpoints, then quotient by the star automorphisms."""
    points = list(product(range(a+1), range(b+1)))
    bits = range(len(points))

    def mid(i, j):
        if i == j:
            return i
        return 0 if i*j else None

    bit = {p: 1 << i for i, p in enumerate(points)}
    mids = [[bit.get((mid(i, k), mid(j, l)), 0) for k, l in points]
            for i, j in points]

    def members(s):
        return [i for i in bits if s >> i & 1]

    def close(s):
        while True:
            old = s
            for i, j in combinations(members(s), 2):
                s |= mids[i][j]
            if old == s:
                return s

    generators = []
    for axis, size in enumerate((a, b)):
        for l in range(1, size):
            swap = {l: l+1, l+1: l}
            generators.append([bit[i, swap.get(j, j)] if axis else bit[swap.get(i, i), j]
                               for i, j in points])
    if a == b:
        generators.append([bit[j, i] for i, j in points])
    orbit, reps = {}, []

    def index(s):
        s = close(s)
        if s not in orbit:
            queue = [s]
            v = len(reps)
            orbit[s] = v
            reps.append(s)
            for mask in queue:
                subset = members(mask)
                for g in generators:
                    image = sum(g[i] for i in subset)
                    if image not in orbit:
                        orbit[image] = v
                        queue.append(image)
        return orbit[s]

    index(0)
    edges, faces = [], []
    for s in reps:  # breadth first, including newly discovered closed sets
        i = orbit[s]
        add = {j: index(s | 1 << j) for j in bits if not s >> j & 1}
        edges.extend((i, x) for x in add.values())
        if s:
            faces.extend((i, add[j], add[k], index(s | 1 << j | 1 << k))
                         for j, k in combinations(add, 2))

    def sq(i, j):
        return sum((0 if x == y else 2 if x*y else 1)**2
                   for x, y in zip(points[i], points[j]))

    # Solve for 2W. A pair and its midpoint closure have identical width.
    distance = {1: (2, 0, 0), 2: (0, 2, 0), 4: (4, 0, 0),
                5: (0, 0, 2), 8: (0, 4, 0)}
    fixed = {i: ZERO for i, s in enumerate(reps) if s.bit_count() <= 1}
    for i, j in combinations(bits, 2):
        v = distance[sq(i, j)]
        assert fixed.setdefault(index(1 << i | 1 << j), v) == v
    var = {i: k for k, i in enumerate(i for i in range(len(reps)) if i not in fixed)}
    rows = {}

    def addrow(terms, rhs=ZERO):
        t = list(rhs)
        r = []
        for i, z in terms:
            if i in var:
                r.append((var[i], z))
            else:
                t = [x-z*y for x, y in zip(t, fixed[i])]
        row = collect(r)
        if row:
            rows[row, tuple(t)] = None
        else:
            assert nonnegative([-z for z in t])

    for i, j in edges:
        addrow([(j, 1), (i, -1)])
    for i, j, k, l in faces:
        addrow([(j, 1), (k, 1), (i, -1), (l, -1)])
    raw = list(rows)
    for triple in combinations(bits, 3):
        i = index(sum(1 << j for j in triple))
        addrow([(i, -2)], tuple(-sum(t) for t in zip(*(
            distance[sq(j, k)] for j, k in combinations(triple, 2)))))
    assert len(reps) == len(var) + len(fixed)
    return raw, list(rows), var, var[index((1 << len(bits))-1)], len(orbit)


# Sorted active row numbers for the six exact basic solutions.
BASES = {
    (2, 3, 0): """
        622 629 634 642 655 667 672 686 687 711 719 723 729 732 758 773 788 817 826 831 832 851
        872 877 887 891 894 944 948 966 968 969 1018 1039 1072 1078 1080 1082 1096 1111 1120 1135
        1156 1200 1221 1239 1249 1258 1301 1308 1341 1353 1380 1406 1453 1462 1498 1510 1515 1520
        1525 1527 1545 1565 1571 1580 1588 1599 1601 1626 1637 1641 1668 1676 1690 1699 1700 1703
        1717 1739 1763 1784 1785 1801 1816 1823 1831 1834 1835 1849 1857 1861 1868 1879 1888 1892
        1910 1922 1927 1949 1961 1975 1991 1993 2013 2045 2067 2078 2081 2083 2087 2088 2101 2105
        2112 2115 2130 2134 2135 2144 2145""",
    (2, 3, 1): """
        429 676 681 687 711 719 723 728 730 744 746 792 795 807 817 826 829 872 887 891 894 899
        906 908 909 943 962 968 984 986 991 993 1009 1013 1030 1078 1098 1105 1191 1198 1214 1221
        1258 1264 1272 1285 1305 1313 1325 1332 1359 1368 1384 1411 1447 1464 1538 1550 1574 1579
        1590 1592 1593 1601 1627 1641 1665 1672 1676 1702 1710 1713 1725 1757 1781 1801 1819 1826
        1840 1854 1857 1858 1859 1881 1889 1894 1899 1908 1918 1933 1953 1954 1958 1968 1982 1990
        2003 2004 2007 2014 2019 2030 2043 2053 2067 2082 2092 2108 2128 2129 2134 2136 2139 2140
        2151 2152 2153 2160 2161 2163 2164""",
    (3, 3, 0): """
        95 1133 1140 1141 1152 1165 1174 1186 1190 1192 1196 1198 1202 1213 1270 1291 1293 1315
        1331 1335 1350 1352 1409 1411 1436 1446 1452 1462 1467 1481 1497 1499 1521 1540 1547 1553
        1607 1657 1705 1713 1719 1730 1737 1760 1762 1801 1854 1913 1940 1950 1954 1978 2035 2050
        2073 2081 2088 2093 2105 2141 2194 2217 2220 2222 2231 2250 2253 2276 2309 2374 2388 2405
        2426 2499 2505 2507 2515 2521 2545 2578 2602 2607 2623 2656 2660 2663 2681 2697 2727 2742
        2811 2829 2836 2846 2848 2859 2879 2884 2892 2898 2911 2937 2971 3016 3032 3039 3061 3067
        3073 3074 3095 3101 3116 3135 3163 3178 3240 3298 3306 3348 3375 3386 3387 3413 3428 3506
        3519 3588 3602 3605 3629 3667 3676 3680 3703 3707 3709 3730 3743 3756 3768 3771 3773 3786
        3822 3839 3855 3874 3876 3884 3892 3917 3934 3963 4004 4049 4056 4065 4072 4082 4086 4092
        4108 4130 4136 4140 4146 4167 4179 4222 4263 4292 4309 4334 4354 4385 4397 4404 4435 4460
        4483 4492 4511 4514 4516 4528 4549 4591 4613 4635 4648 4663 4689 4692 4711 4739 4746 4747
        4764 4765 4776 4786 4797 4801 4806 4807""",
    (3, 3, 1): """
        130 1165 1174 1186 1191 1196 1201 1213 1214 1216 1291 1292 1293 1315 1331 1333 1335 1342
        1349 1350 1400 1408 1409 1440 1441 1447 1457 1462 1470 1484 1521 1553 1598 1657 1689 1712
        1721 1737 1767 1768 1769 1791 1807 1857 1948 1957 1961 2005 2027 2034 2037 2043 2053 2064
        2090 2093 2101 2114 2143 2217 2224 2237 2258 2265 2295 2333 2345 2460 2487 2505 2512 2593
        2604 2623 2628 2656 2663 2681 2685 2687 2688 2746 2811 2843 2846 2856 2889 2901 2906 2907
        2926 2938 2939 2950 2967 2971 2995 3101 3116 3119 3154 3178 3194 3212 3220 3243 3253 3272
        3291 3297 3300 3348 3379 3386 3428 3430 3436 3476 3507 3520 3523 3581 3590 3643 3652 3680
        3707 3709 3743 3756 3760 3774 3783 3786 3800 3830 3840 3851 3883 3902 3917 3929 3959 3963
        3973 4023 4030 4044 4049 4064 4068 4069 4077 4108 4129 4168 4171 4176 4215 4238 4264 4283
        4296 4320 4338 4354 4361 4421 4427 4444 4454 4463 4465 4477 4487 4500 4514 4520 4546 4555
        4564 4567 4599 4613 4617 4630 4694 4719 4736 4749 4761 4764 4776 4782 4786 4791 4795 4796
        4804 4806 4813 4814 4815 4821 4822 4823""",
    (3, 4, 0): """
        1625 6439 6446 6451 6463 6500 6504 6515 6518 6543 6559 6564 6571 6586 6589 6625 6638 6688
        6716 6718 6764 6779 6805 6819 6827 6828 6838 6846 6865 6877 6878 6910 6923 6957 6983 6989
        6992 6999 7004 7023 7044 7062 7066 7073 7095 7112 7160 7165 7189 7194 7228 7238 7263 7441
        7470 7476 7516 7524 7532 7542 7561 7571 7620 7643 7645 7686 7716 7722 7729 7738 7741 7784
        7818 7819 7851 7854 7861 7871 7875 7912 7924 7951 7980 7986 8076 8147 8212 8237 8277 8325
        8330 8335 8383 8485 8508 8531 8543 8554 8565 8569 8586 8598 8605 8612 8620 8657 8683 8696
        8751 8817 8825 8839 8847 8870 8877 8882 8887 8910 8925 8957 9071 9089 9116 9139 9262 9285
        9348 9420 9436 9439 9479 9533 9538 9555 9579 9602 9660 9677 9733 9736 9741 9742 9761 9784
        9818 9828 9893 9917 9954 10031 10075 10111 10114 10139 10141 10160 10268 10273 10321 10363
        10382 10389 10403 10406 10441 10446 10452 10464 10471 10489 10558 10611 10623 10650 10672
        10681 10716 10735 10742 10751 10768 10772 10785 10802 10807 10809 10815 10824 10861 10868
        10882 10928 10937 10953 11041 11190 11194 11208 11234 11240 11262 11298 11318 11323 11326
        11332 11342 11358 11367 11394 11401 11413 11416 11427 11442 11449 11473 11522 11539 11550
        11565 11571 11605 11624 11634 11645 11685 11724 11738 11770 11867 11897 11909 11916 11989
        12102 12143 12162 12173 12186 12195 12231 12232 12250 12291 12301 12346 12408 12449 12461
        12482 12489 12498 12506 12532 12620 12637 12691 12726 12755 12756 12853 12863 12907 12933
        12999 13037 13061 13066 13074 13110 13120 13125 13300 13335 13340 13373 13404 13439 13463
        13505 13510 13536 13565 13658 13765 13782 13953 13956 13965 13980 14010 14045 14074 14109
        14116 14133 14149 14150 14159 14174 14185 14203 14205 14213 14229 14234 14250 14256 14346
        14411 14423 14442 14443 14451 14466 14489 14530 14589 14621 14625 14668 14753 14779 14782
        14790 14822 14857 14911 14942 15001 15006 15011 15049 15060 15072 15099 15178 15187 15248
        15268 15294 15299 15304 15305 15324 15346 15357 15375 15407 15483 15537 15563 15603 15607
        15622 15684 15727 15757 15758 15763 15893 15929 15949 15982 15999 16019 16109 16132 16160
        16220 16230 16244 16303 16400 16419 16444 16447 16450 16493 16556 16564 16568 16605 16634
        16648 16673 16685 16693 16716 16726 16741 16743 16769 16781 16817 16848 16884 16951 16972
        17044 17053 17072 17158 17211 17267 17279 17310 17326 17373 17415 17448 17651 17663 17679
        17799 17828 17840 17844 17901 17929 17970 17974 17995 18088 18128 18181 18182 18195 18221
        18285 18345 18382 18392 18420 18431 18504 18510 18535 18570 18574 18585 18641 18684 18742
        18822 18839 18860 18890 18945 18952 18976 19026 19029 19036 19122 19331 19352 19444 19475
        19504 19514 19554 19598 19668 19736 19746 19807 19842 19874 19910 19976 19998 20052 20060
        20111 20140 20163 20165 20169 20197 20249 20278 20406 20461 20520 20603 20617 20689 20728
        20737 20789 20790 20819 20911 20916 20967 20987 21015 21030 21043 21171 21175 21182 21200
        21218 21243 21289 21292 21298 21327 21351 21357 21410 21487 21492 21496 21514 21587 21637
        21650 21702 21792 21799 21812 21839 21866 21874 21910 21921 21947 21961 21999 22010 22076
        22112 22118 22119 22123 22145 22170 22174 22176 22209 22224 22253 22287 22290 22291 22327
        22365 22399 22427 22440 22472 22522 22532 22600 22613 22642 22646 22688 22701 22716 22729
        22733 22739 22748 22754 22758 22769 22824 22843 22862 22879 22902 22930 22941 22960 23025
        23031 23042 23074 23075 23132 23154 23204 23244 23256 23298 23329 23349 23373 23408 23420
        23429 23465 23474 23498 23526 23599 23607 23624 23651 23676 23690 23711 23725 23757 23857
        23890 23911 23975 24035 24070 24097 24104 24122 24154 24164 24197 24207 24246 24259 24322
        24367 24444 24445 24483 24575 24591 24599 24657 24663 24676 24678 24756 24762 24794 24803
        24806 24901 24989 25089 25108 25175 25214 25222 25299 25384 25460 25470 25483 25496 25499
        25526 25557 25564 25594 25607 25620 25629 25635 25723 25784 25821 25849 25871 25884 25898
        26034 26055 26064 26099 26106 26154 26171 26180 26215 26235 26259 26319 26326 26362 26400
        26403 26411 26421 26508 26568 26617 26636 26642 26692 26703 26712 26745 26767 26775 26851
        27004 27052 27085 27145 27221 27243 27247 27277 27294 27310 27338 27352 27363 27380 27382
        27410 27430 27439 27454 27480 27508 27592 27684 27710 27735 27750 27755 27772 27776 27777
        27790 27830 27853 27927 27935 27961 27993 28004 28019 28027 28068 28080 28143 28187 28196
        28208 28214 28222 28236 28240 28276 28279 28290 28299 28304 28342 28347 28373 28383 28385
        28390 28491 28508 28523 28564 28602 28608 28650 28668 28689 28742 28789 28790 28796 28807
        28836 28846 28874 28905 29054 29104 29107 29115 29135 29146 29164 29175 29261 29266 29292
        29320 29331 29337 29357 29367 29467 29474 29496 29500 29543 29590 29604 29623 29627 29630
        29663 29685 29694 29706 29725 29747 29763 29773 29792 29798 29803 29878 29891 29910 29923
        29963 30059 30114 30122 30123 30130 30203 30208 30212 30248 30257 30266 30269 30289 30357
        30383 30403 30404 30408 30444 30501 30555 30562 30645 30737 30764 30785 30802 30836 30868
        30882 30885 30891 30915 30917 30924 30934 30976 30988 30996 31003 31014 31025 31036 31045
        31046 31081 31103 31125 31135 31144 31149 31156 31173 31178 31212 31229 31238 31288 31319
        31334 31335 31351 31354 31381 31388 31401 31428 31436 31448 31458 31476 31498 31544 31549
        31558 31577 31594 31602 31613 31622 31635 31670 31674 31716 31731 31738 31758 31765 31767
        31770 31800 31807 31810 31820 31834 31839 31868 31873 31880 31894 31907 31938 31942 31949
        31956 31963 31973 31984 32007 32008 32013 32015 32017""",
    (3, 4, 1): """
        6500 6504 6515 6527 6559 6564 6569 6574 6586 6625 6715 6716 6725 6766 6777 6803 6819 6838
        6846 6851 6854 6877 6878 6879 6923 6928 6954 6956 6957 6982 6988 7009 7035 7038 7040 7066
        7070 7082 7143 7144 7152 7160 7189 7194 7198 7202 7206 7231 7284 7413 7449 7476 7509 7518
        7521 7531 7556 7574 7577 7578 7589 7593 7636 7645 7660 7730 7740 7741 7795 7811 7826 7876
        7900 7908 7967 7983 7984 8027 8073 8075 8095 8101 8130 8203 8237 8262 8328 8333 8338 8349
        8463 8479 8499 8525 8534 8536 8542 8552 8629 8637 8638 8653 8662 8681 8695 8716 8717 8734
        8755 8808 8833 8837 8839 8870 8877 8883 8938 9080 9089 9098 9106 9130 9139 9156 9166 9285
        9308 9347 9538 9540 9551 9557 9567 9568 9602 9627 9656 9676 9712 9726 9735 9749 9787 9803
        9826 9828 9839 9842 9850 9941 10059 10099 10104 10141 10151 10178 10203 10228 10265 10282
        10310 10317 10328 10341 10363 10375 10382 10391 10393 10400 10423 10446 10464 10482 10502
        10545 10709 10740 10772 10785 10790 10801 10812 10823 10827 10830 10863 10882 10889 10925
        10994 11068 11088 11152 11161 11197 11240 11263 11298 11304 11323 11326 11345 11351 11353
        11356 11385 11392 11397 11412 11444 11495 11498 11515 11522 11571 11599 11678 11781 11825
        11897 11937 11948 11972 12071 12115 12136 12137 12143 12147 12166 12173 12181 12207 12216
        12231 12274 12326 12341 12400 12445 12498 12519 12527 12617 12619 12620 12637 12668 12806
        12823 12849 12879 12928 12994 13023 13037 13052 13062 13071 13074 13078 13131 13155 13165
        13178 13203 13295 13309 13340 13346 13443 13449 13478 13502 13510 13535 13550 13628 13656
        13670 13685 13769 13775 13785 13926 13949 13956 13961 14059 14060 14090 14095 14109 14135
        14185 14213 14229 14250 14268 14292 14385 14403 14412 14444 14450 14451 14462 14472 14492
        14493 14506 14535 14540 14549 14616 14626 14643 14818 14822 14832 14839 14855 14936 14982
        15063 15097 15102 15112 15124 15188 15196 15215 15268 15300 15302 15375 15407 15485 15495
        15507 15531 15563 15564 15593 15602 15668 15714 15736 15738 15747 15760 15777 15850 15867
        15885 15888 15890 15892 15916 15944 15946 15964 15991 16014 16052 16134 16148 16182 16201
        16203 16235 16252 16273 16306 16323 16361 16416 16440 16461 16481 16536 16592 16594 16603
        16645 16711 16726 16737 16758 16768 16813 16826 16867 16891 16951 16957 16958 16972 16978
        16985 17066 17088 17124 17159 17258 17279 17317 17346 17381 17384 17445 17458 17524 17564
        17695 17706 17713 17740 17762 17769 17791 17798 17822 17823 17835 17889 17940 17991 18066
        18156 18224 18290 18345 18360 18436 18440 18459 18504 18510 18610 18627 18683 18730 18753
        18775 18822 18844 18857 18870 18901 18955 18992 19008 19022 19248 19342 19386 19394 19431
        19444 19449 19464 19489 19514 19541 19615 19665 19684 19712 19720 19797 19832 19908 19939
        19973 20019 20072 20096 20113 20153 20275 20286 20344 20420 20461 20544 20692 20737 20776
        20834 20839 20875 20933 20950 20956 20967 20986 20991 20992 21005 21015 21018 21050 21175
        21200 21210 21235 21256 21257 21288 21298 21299 21321 21401 21487 21491 21516 21529 21613
        21650 21678 21698 21729 21750 21782 21791 21813 21840 21862 21870 21876 21913 21918 21932
        21938 21967 21975 21983 22081 22110 22119 22126 22154 22269 22304 22312 22356 22360 22364
        22395 22426 22431 22456 22474 22494 22526 22706 22729 22733 22740 22743 22768 22769 22784
        22786 22841 22849 22864 22896 22941 22986 23007 23025 23036 23039 23046 23088 23114 23135
        23151 23154 23244 23258 23271 23346 23347 23359 23393 23414 23415 23464 23466 23492 23506
        23512 23516 23531 23549 23553 23572 23612 23614 23651 23678 23689 23699 23728 23759 23799
        23809 23818 23834 23845 23864 23919 23922 23935 23969 24055 24072 24083 24104 24107 24121
        24151 24190 24255 24256 24322 24366 24379 24408 24457 24463 24485 24528 24615 24673 24718
        24723 24755 24766 24835 24853 24886 24924 24987 25079 25098 25105 25117 25171 25292 25334
        25349 25375 25398 25482 25497 25512 25517 25528 25531 25549 25597 25614 25757 25782 25784
        25792 25794 25801 25829 25844 25849 25859 25959 26012 26034 26107 26140 26190 26196 26222
        26272 26289 26346 26364 26385 26426 26440 26450 26503 26520 26532 26554 26558 26630 26696
        26754 26789 26791 26873 26932 26968 26994 27020 27074 27083 27122 27140 27165 27168 27200
        27257 27283 27294 27295 27331 27340 27366 27382 27389 27398 27404 27417 27430 27434 27496
        27510 27516 27528 27587 27641 27650 27684 27694 27710 27733 27774 27795 27824 27848 27872
        27890 27952 27998 28009 28017 28027 28080 28130 28147 28168 28179 28184 28192 28201 28299
        28300 28309 28333 28339 28345 28383 28399 28425 28497 28504 28586 28605 28632 28689 28704
        28722 28742 28818 28856 28863 28926 28940 28966 28988 29029 29052 29059 29077 29091 29109
        29148 29158 29169 29175 29177 29257 29276 29301 29361 29406 29413 29481 29498 29561 29566
        29568 29576 29577 29594 29638 29648 29715 29730 29740 29810 29873 29898 29902 29934 29979
        30015 30121 30122 30154 30223 30240 30314 30330 30342 30373 30409 30430 30440 30451 30498
        30527 30541 30603 30647 30666 30674 30721 30726 30741 30761 30764 30791 30806 30811 30853
        30894 30904 30915 30951 30973 30980 30989 30996 31014 31022 31025 31036 31050 31052 31069
        31076 31083 31103 31106 31122 31140 31163 31219 31221 31231 31278 31295 31303 31322 31331
        31340 31353 31357 31367 31380 31387 31405 31438 31443 31455 31460 31489 31508 31512 31544
        31551 31557 31617 31619 31634 31714 31722 31727 31734 31758 31765 31767 31768 31770 31784
        31807 31839 31874 31878 31880 31887 31903 31956 31969 31972 31989 31999 32006 32009 32012
        32013 32015 32021 32024 32026 32033 32034 32036 32037""",
}


def verify_grids():
    for (a, b), expected in {
            (2, 3): [(22, -6, 0), (10, 0, 0)],
            (3, 3): [(32, -10, 0), (14, -1, 0)],
            (3, 4): [(42, -14, 0), (18, -2, 0)]}.items():
        raw, tri, var, top, closed = grid(a, b)
        for k, rows in enumerate((raw, tri)):
            ids = list(map(int, BASES[a, b, k].split()))
            assert len(ids) == len(var)
            cost = Counter({top: -1})
            x, y = recover(rows, ids, cost)
            check(rows, x, y, cost, False, nonnegative)
            assert x[top] == expected[k]
            print(f'G{a}{b} W0-{2+k}: {closed} closed, {len(var)} variables, '
                  f'{len(rows)} rows, 2*max {expected[k]}')


def solve(rows, cost, parameters=None):
    """Small dual simplex. The complement of the width is used for maxima.
    A rational ordering proxy chooses pivots only. Exact checks decide success.
    """
    n = 1 + max(max(cost), max(i for row, _ in rows for i, z in row))
    order = parameters or (10**9, isqrt(2*10**18), 0)
    table = []
    for r, b in rows:
        a = [0]*n
        for i, t in r:
            a[i] = t
        table.append(a + [-z for z in b])
    table.append([cost[i] for i in range(n)] + [0]*3)
    out = list(range(n))
    basic = list(range(n, n+len(rows)))
    for _ in range(5000):
        h = min(range(len(rows)), key=lambda k: dot(table[k][-3:], order))
        if dot(table[h][-3:], order) >= 0:
            break
        row = table[h]
        j = min((j for j in range(n) if row[j] > 0),
                key=lambda j: Q(table[-1][j], row[j]))
        out[j], basic[h] = basic[h], out[j]
        a, row[j] = row[j], -1
        row = [Q(-v, a) for v in row]
        support = [(i, v) for i, v in enumerate(row) if v]
        for k, other in enumerate(table):
            if k != h and other[j]:
                t, other[j] = other[j], 0
                for i, v in support:
                    other[i] += t*v
        table[h] = row
    else:
        raise ArithmeticError("pivot limit")
    x = [ZERO]*n
    for i, r in zip(basic, table):
        if i < n:
            x[i] = tuple(r[-3:])
    y = {i-n: z for i, z in zip(out, table[-1]) if i >= n}
    sign = nonnegative if parameters is None else lambda v: dot(v, parameters) >= 0
    val = check(rows, x, y, cost, True, sign)
    assert tuple(table[-1][-3:]) == val
    return val, x


def small_orbits(kind):
    if kind == 'D':
        n = 7
        keys = [((s & 7).bit_count(), (s >> 3).bit_count()) for s in range(128)]
        pairs = {(2, 0): (2, 0, 0), (0, 2): (2, 0, 0), (1, 1): (0, 1, 0)}
    else:
        if kind == 'F':
            n = 9
            points = list(product(range(3), repeat=2))
            group = [[3*g[i]+h[j] if k else 3*h[j]+g[i] for i, j in points]
                     for g, h, k in product(permutations(range(3)),
                                             permutations(range(3)), range(2))]
            pairs = {3: (2, 0, 0), 10: (0, 2, 0)}
        else:
            assert kind == 'H'
            n = 7
            group = [[(a*i+b) % 6 for i in range(6)]+[6]
                     for a, b in product([1, -1], range(6))]
            pairs = {65: (1, 0, 0), 3: (0, 1, 0), 5: (0, 0, 1), 9: (2, 0, 0)}
        keys = [min(sum(1 << g[i] for i in range(n) if s >> i & 1) for g in group)
                for s in range(1 << n)]
    reps = list(dict.fromkeys(keys))
    assert {keys[s] for s in range(1 << n) if s.bit_count() == 2} == set(pairs)
    return n, reps, [reps.index(k) for k in keys], pairs


def small_lp(data, tri, objective):
    n, reps, index, pairs = data
    N, cost, rows = len(reps), Counter(), {}

    def add(terms, b=ZERO):
        rows[collect(terms), b] = None

    for k, distance in pairs.items():
        for t in (-1, 1):
            add([(reps.index(k), t)], tuple(t*z for z in distance))
    for s, i in enumerate(index):
        if s.bit_count() < 2:
            add([(i, -1)])
        plus = [1 << x for x in range(n) if not s >> x & 1]
        for x in plus:
            add([(index[s | x], 1), (i, -1)])
        if s:
            for x, y in combinations(plus, 2):
                add([(index[s | x], 1), (index[s | y], 1),
                     (i, -1), (index[s | x | y], -1)])
        if tri and s.bit_count() == 3:
            add([(index[s ^ (1 << j)], 1) for j in range(n) if s >> j & 1]+[(i, -2)])
        if s.bit_count() >= 3 and objective in ('inf', 'sum'):
            j = N + (i if objective == 'sum' else 0)
            if objective == 'sum':
                cost[j] += 1  # multiplicity of the labelled orbit
            else:
                cost[j] = 1
            for t in (-1, 1):
                r = [(j, 1), (i, -t)]
                m = s
                while m:
                    r.append((index[m], t*(-1)**m.bit_count()))
                    m = (m-1) & s
                add(r)  # empty width is zero
    if objective == 'min':
        cost[index[-1]] = 1
    if objective == 'max':
        for t in (-1, 1):
            add([(index[-1], t), (N, t)], (50*t, 0, 0))
        cost[N] = 1
    return list(rows), cost


def verify_small():
    for kind, lo, maxima in [('D', (2, 0), [(-8, 10), (-3, 5)]),
                             ('F', (0, 2), [(24, -8), (12, -3)])]:
        data = small_orbits(kind)
        for tri in (0, 1):
            for obj in ('min', 'max', 'inf', 'sum'):
                val, _ = solve(*small_lp(data, tri, obj))
                a, b, c = val
                assert c == 0
                if obj == 'max':
                    a, b = 50-a, -b
                    expected = maxima[tri]
                elif obj == 'min':
                    expected = lo
                elif kind == 'F':
                    expected = (0, 0)
                elif obj == 'sum':
                    expected = (28, Q(-39, 2))
                elif tri:
                    expected = (Q(26, 9), -2)
                    # Independently check the kernel witness, including its norm.
                    table = [
                        (0, 0), (0, 0), (36, 0), (28, 18), (0, 0), (0, 18),
                        (18, 18), (-97, 108), (36, 0), (18, 18), (0, 36),
                        (-82, 99), (41, 9), (5, 36), (-31, 63), (-67, 90),
                        (-16, 54), (-52, 81), (-52, 81), (-52, 81), (52, -36)]
                    for row, rhs in small_lp(data, tri, obj)[0]:
                        assert nonnegative([sum(z*table[i][k] for i, z in row)
                                            - 18*rhs[k] for k in range(2)] + [0])
                else:
                    expected = (Q(96, 103), Q(-66, 103))
                assert (a, b) == expected
                print(f'{kind} W0-{tri+2} {obj}: {a} + ({b}) sqrt(2)')


def verify_hexagon():
    data = small_orbits('H')
    # R = 1. The polygon of parameters is split along 2u-v = 1.
    vertices = [(1, Q(5, 3)), (1, 2), (Q(3, 2), 2), (2, 2), (Q(4, 3), Q(5, 3))]
    for tri in (0, 1):
        rows, cost = small_lp(data, tri, 'max')
        for u, v in vertices:
            p = (1, u, v)
            val, _ = solve(rows, cost, p)
            assert 50 - dot(val, p) == (3*u if tri else min(6, 3+6*u-3*v))
        # At an interior point the dual gives the indicated global affine upper bound.
        val, _ = solve(rows, cost, (10, 11, 18))
        assert val == ((50, -3, 0) if tri else (47, -6, 3))
    n, reps, index, pairs = data
    # Twice the arc weights in the basis R, L1, L2.
    weights = [(0, 2, -1), (-2, -1, 2), (2, 0, -1)]
    cuts = [(sum(1 << ((i+j) % 6) for j in range(l)), w)
            for l, w in enumerate(weights, 1) for i in range(6)]
    widths = []
    for s in range(1 << n):
        w = tuple(sum(v[k] for c, v in cuts if s & c and s & ~c) for k in range(3))
        widths.append(w)
        if s.bit_count() == 2:
            assert w == tuple(2*z for z in pairs[reps[index[s]]])
        for k in range(3):
            assert sum((-1)**t.bit_count()*widths[t][k] for t in range(s+1)
                       if t & s == t) == w[k]
    assert widths[-1] == (0, 6, 0)
    print('H6: two parametric LPs and 128 exact Crofton widths verified')


def verify_geometry():
    w = (-3, 1, 1, 1)
    assert sum(w) == 0 and sum(w[i]*w[j]*(1 if not i*j else 4)
                               for i, j in product(range(4), repeat=2) if i != j) == 6
    # Diameter on o,A1,B1 and o,A1,B2. Discrete and injective Steiner
    # tests use two triangles with a common diagonal in a unit square.
    # Each tuple represents a + b sqrt(2) + c sqrt(5).
    def failure(union, intersection, triangle):
        gap = tuple(x+y-2*z for x, y, z in zip(union, intersection, triangle))
        assert gap != ZERO and nonnegative(gap)
    failure((2, 0, 0), (1, 0, 0), (0, 1, 0))
    failure((3, 0, 0), (0, 1, 0), (2, 0, 0))
    failure((1, 1, 0), (0, 1, 0), (1, Q(1, 2), 0))
    # Every row/column cut on the nine corners has weight sqrt(2)-1,
    # every singleton has weight 2-sqrt(2).
    cells = list(product(range(3), repeat=2))
    for x, y in combinations(cells, 2):
        count = 2*sum(i != j for i, j in zip(x, y))
        assert (4-count, count-2) == ((2, 0) if count == 2 else (0, 2))
    # The symmetric differences of the two sides determine the l1 distance.
    points = list(product(range(4), repeat=2))
    for x, y in product(points, repeat=2):
        assert sum((x[k] == l) != (y[k] == l) for k in (0, 1) for l in (1, 2, 3)) == sum(
            0 if i == j else 2 if i*j else 1 for i, j in zip(x, y))
    # Every positive cut must respect the following midpoint equalities.
    for mask in range(0, 1 << 16, 2):
        def hit(i, j):
            return mask >> (4*i+j) & 1
        if any(hit(i, j) and hit(k, l) for i, j, k, l in product(range(1, 4), repeat=4)
               if i != k and j != l):
            continue
        if any(hit(i, 0) and sum(hit(i, j) for j in range(1, 4)) < 2
               for i in range(1, 4)):
            continue
        if any(hit(0, j) and sum(hit(i, j) for i in range(1, 4)) < 2
               for j in range(1, 4)):
            continue
        assert not (hit(1, 0) and hit(0, 1))
    for a, b in ((2, 3), (3, 3), (3, 4)):
        # Ordered corner counts and the coefficients of the sum of squares.
        corners = list(product(range(a), range(b)))
        counts = Counter((i != k)+(j != l) for (i, j), (k, l) in product(corners, repeat=2))
        assert counts == {0: a*b, 1: a*b*(a+b-2), 2: a*b*(a-1)*(b-1)}
        print(f'G{a}{b} pair maximum: 4*({a+b-2} + {(a-1)*(b-1)} sqrt(2))/{a*b}')
    assert 17**2 > 2*12**2  # axial energy is convex in the class mass
    # Six half-books on the 16 marks. On transverse triples use a common
    # restriction by construction. Cross overlaps compare both chart orders.
    charts = [{p for p in points if p[k] in (0, i)}
              for k in range(2) for i in range(1, 4)]
    assert set.union(*charts) == set(points)

    def square(subset, k):
        # Twice the width by a boundary walk in the unfolded chart.
        cycle = [(0, 0), (1, 0), (1, 1), (0, 1)]
        coords = [(int(x[k] > 0), int(x[1-k] > 0)) for x in subset]
        hull = [x for x in cycle if x in coords]
        assert len(hull) == len(subset)
        steps = Counter((x-u)**2 + (y-v)**2 for (x, y), (u, v)
                        in zip(hull, hull[1:]+hull[:1]))
        return steps[1], steps[2], 0

    checks = 0
    for i, j in combinations(range(6), 2):
        common = charts[i] & charts[j]
        if i//3 == j//3:
            assert common == {x for x in points if x[i//3] == 0}
        else:
            assert common == set(product([0, i+1], [0, j-2]))
            for l in range(5):
                for s in combinations(common, l):
                    assert square(s, 0) == square(s, 1)
                    checks += 1
    assert checks == 144
    print('Midpoint cuts, mass coefficients and 144 quadrant comparisons verified')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    verify_geometry()
    verify_small()
    verify_hexagon()
    verify_grids()
