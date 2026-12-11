import BenchPart00
import BenchPart01
import BenchPart02
import BenchPart03
import BenchPart04
import BenchPart05
import BenchPart06
import BenchPart07
import BenchPart08
import BenchPart09
import BenchPart10
import BenchPart11
import BenchPart12
import BenchPart13
import BenchPart14
import BenchPart15
import BenchPart16
import BenchPart17
import BenchPart18
import BenchPart19
import BenchPart20

/-! Доказательство целой ветви из всех проверенных плиток. -/

namespace BenchTree
open PaletteTiles PaletteClosed
theorem done2203 : Closed s2203 := closeTile (noneClosed) 6 _ t2203
theorem done2083 : Closed s2083 := closeTile (noneClosed) 6 _ t2083
theorem done2045 : Closed s2045 := closeTile (addClosed done2083 (noneClosed)) 11 _ t2045
theorem done2032 : Closed s2032 := closeTile (addClosed done2045 (noneClosed)) 7 _ t2032
theorem done2031 : Closed s2031 := closeTile (addClosed done2032 (noneClosed)) 11 _ t2031
theorem done1950 : Closed s1950 := closeTile (noneClosed) 8 _ t1950
theorem done1907 : Closed s1907 := closeTile (noneClosed) 6 _ t1907
theorem done1842 : Closed s1842 := closeTile (noneClosed) 11 _ t1842
theorem done1841 : Closed s1841 := closeTile (addClosed done1842 (noneClosed)) 8 _ t1841
theorem done1808 : Closed s1808 := closeTile (noneClosed) 8 _ t1808
theorem done1767 : Closed s1767 := closeTile (noneClosed) 8 _ t1767
theorem done1717 : Closed s1717 := closeTile (noneClosed) 7 _ t1717
theorem done1647 : Closed s1647 := closeTile (noneClosed) 9 _ t1647
theorem done1595 : Closed s1595 := closeTile (noneClosed) 10 _ t1595
theorem done1580 : Closed s1580 := closeTile (addClosed done1595 (addClosed done1647 (noneClosed))) 8 _ t1580
theorem done1579 : Closed s1579 := closeTile (addClosed done1717 (addClosed done1580 (noneClosed))) 9 _ t1579
theorem done1530 : Closed s1530 := closeTile (noneClosed) 7 _ t1530
theorem done1479 : Closed s1479 := closeTile (noneClosed) 7 _ t1479
theorem done1472 : Closed s1472 := closeTile (addClosed done1479 (addClosed done1530 (noneClosed))) 8 _ t1472
theorem done1433 : Closed s1433 := closeTile (noneClosed) 8 _ t1433
theorem done1376 : Closed s1376 := closeTile (noneClosed) 8 _ t1376
theorem done1375 : Closed s1375 := closeTile (addClosed done1433 (addClosed done1472 (addClosed done1376 (noneClosed)))) 8 _ t1375
theorem done1374 : Closed s1374 := closeTile (addClosed done1841 (addClosed done1907 (addClosed done1375 (addClosed done1808 (addClosed done1950 (addClosed done1579 (addClosed done1767 (noneClosed)))))))) 7 _ t1374
theorem done1373 : Closed s1373 := closeTile (addClosed done2203 (addClosed done1374 (addClosed done2031 (noneClosed)))) 7 _ t1373
theorem done1335 : Closed s1335 := closeTile (noneClosed) 8 _ t1335
theorem done1305 : Closed s1305 := closeTile (addClosed done1335 (noneClosed)) 10 _ t1305
theorem done1264 : Closed s1264 := closeTile (noneClosed) 8 _ t1264
theorem done1231 : Closed s1231 := closeTile (addClosed done1264 (noneClosed)) 8 _ t1231
theorem done1197 : Closed s1197 := closeTile (noneClosed) 9 _ t1197
theorem done1131 : Closed s1131 := closeTile (noneClosed) 10 _ t1131
theorem done1093 : Closed s1093 := closeTile (addClosed done1131 (noneClosed)) 13 _ t1093
theorem done1052 : Closed s1052 := closeTile (noneClosed) 13 _ t1052
theorem done1008 : Closed s1008 := closeTile (noneClosed) 10 _ t1008
theorem done1007 : Closed s1007 := closeTile (addClosed done1197 (addClosed done1093 (addClosed done1008 (addClosed done1052 (noneClosed))))) 10 _ t1007
theorem done981 : Closed s981 := closeTile (noneClosed) 9 _ t981
theorem done930 : Closed s930 := closeTile (noneClosed) 6 _ t930
theorem done891 : Closed s891 := closeTile (addClosed done930 (noneClosed)) 9 _ t891
theorem done753 : Closed s753 := closeTile (noneClosed) 7 _ t753
theorem done713 : Closed s713 := closeTile (addClosed done753 (noneClosed)) 11 _ t713
theorem done707 : Closed s707 := closeTile (addClosed done713 (noneClosed)) 8 _ t707
theorem done655 : Closed s655 := closeTile (noneClosed) 10 _ t655
theorem done654 : Closed s654 := closeTile (addClosed done707 (addClosed done655 (noneClosed))) 10 _ t654
theorem done649 : Closed s649 := closeTile (addClosed done654 (addClosed done981 (addClosed done891 (addClosed done1007 (noneClosed))))) 8 _ t649
theorem done565 : Closed s565 := closeTile (noneClosed) 12 _ t565
theorem done564 : Closed s564 := closeTile (addClosed done1231 (addClosed done649 (addClosed done565 (noneClosed)))) 11 _ t564
theorem done516 : Closed s516 := closeTile (noneClosed) 8 _ t516
theorem done415 : Closed s415 := closeTile (noneClosed) 8 _ t415
theorem done413 : Closed s413 := closeTile (addClosed done415 (noneClosed)) 11 _ t413
theorem done399 : Closed s399 := closeTile (addClosed done413 (noneClosed)) 9 _ t399
theorem done310 : Closed s310 := closeTile (noneClosed) 10 _ t310
theorem done272 : Closed s272 := closeTile (noneClosed) 12 _ t272
theorem done259 : Closed s259 := closeTile (addClosed done310 (addClosed done272 (noneClosed))) 10 _ t259
theorem done227 : Closed s227 := closeTile (addClosed done259 (noneClosed)) 10 _ t227
theorem done174 : Closed s174 := closeTile (noneClosed) 9 _ t174
theorem done149 : Closed s149 := closeTile (addClosed done174 (addClosed done399 (addClosed done227 (noneClosed)))) 10 _ t149
theorem done90 : Closed s90 := closeTile (noneClosed) 16 _ t90
theorem done62 : Closed s62 := closeTile (addClosed done90 (addClosed done149 (noneClosed))) 10 _ t62
theorem done41 : Closed s41 := closeTile (addClosed done516 (addClosed done62 (noneClosed))) 8 _ t41
theorem done6 : Closed s6 := closeTile (noneClosed) 7 _ t6
theorem done5 : Closed s5 := closeTile (addClosed done1305 (addClosed done564 (addClosed done6 (addClosed done1373 (addClosed done41 (noneClosed)))))) 9 _ t5
theorem done1 : Closed s1 := closeTile (addClosed done5 (noneClosed)) 12 _ t1
end BenchTree

#print axioms BenchTree.done1
