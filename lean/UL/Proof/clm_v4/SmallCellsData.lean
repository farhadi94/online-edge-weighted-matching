import UL.Proof.clm_v4.Core
set_option autoImplicit false
set_option maxHeartbeats 8000000

namespace UL.Proof_clm_v4

def smallRawCells00 : List RawCell := [
  ⟨nat_lit 64, nat_lit 32, nat_lit 16, 2070614698, (-2045543591), 11399935126, 5739222581, (-11450169847), 2455530521⟩,
  ⟨nat_lit 64, nat_lit 48, nat_lit 16, (-468762608), 3317724984, 9112333898, 1447855971, (-4102696054), (-4035482394)⟩,
  ⟨nat_lit 64, nat_lit 64, nat_lit 16, (-2244782872), 7730944262, (-682709041), 4820573075, 4116200983, (-12442880111)⟩,
  ⟨nat_lit 80, nat_lit 32, nat_lit 16, 370103076, 1005631689, 225375784, 3253494972, (-212701121), (-1526792735)⟩,
  ⟨nat_lit 80, nat_lit 48, nat_lit 16, (-324407599), 1095165198, (-659422773), 2738721974, 1659634934, (-1831289692)⟩,
  ⟨nat_lit 80, nat_lit 64, nat_lit 16, 426246131, (-3313403483), (-1470056098), 6896351704, 621252917, 2744467945⟩,
  ⟨nat_lit 96, nat_lit 32, nat_lit 16, (-292091928), 146473549, 3721641182, 2432859403, (-1459212898), 350905866⟩,
  ⟨nat_lit 96, nat_lit 48, nat_lit 16, (-139263348), (-1324944658), (-355644275), 4202469454, 963684598, 1161895077⟩,
  ⟨nat_lit 96, nat_lit 64, nat_lit 16, (-1669409847), 315390127, 2169365255, 1698160984, 1846769101, (-64871072)⟩,
  ⟨nat_lit 96, nat_lit 80, nat_lit 16, (-833007232), 1104922030, 6022862889, 1730362937, (-803799441), (-1599423884)⟩,
  ⟨nat_lit 112, nat_lit 32, nat_lit 16, 564060679, (-377694474), 2188722330, 3138655193, (-2006834476), 868714988⟩,
  ⟨nat_lit 112, nat_lit 48, nat_lit 16, 313492769, (-764719686), (-15115408), 2872621425, (-39026151), 1055683349⟩,
  ⟨nat_lit 112, nat_lit 64, nat_lit 16, 30706352, (-586685204), 676028723, 2285103624, 13093190, 917483734⟩,
  ⟨nat_lit 112, nat_lit 80, nat_lit 16, (-4073506), (-690894611), (-194147101), 4227885157, 468236165, 10957139⟩
]
def smallRawCells01 : List RawCell := [
  ⟨nat_lit 128, nat_lit 32, nat_lit 16, (-1023001111), 78344235, 4563126359, 2273972369, (-753731706), 794048950⟩,
  ⟨nat_lit 128, nat_lit 48, nat_lit 16, (-475515564), (-275419112), 1146216284, 1998002642, 603287295, 747284960⟩,
  ⟨nat_lit 128, nat_lit 64, nat_lit 16, (-855721976), 471734023, 1729552190, 912727490, 919123301, (-169954415)⟩,
  ⟨nat_lit 128, nat_lit 80, nat_lit 8, (-2322095848), 991630042, 2574442477, 3239133817, 2848461861, (-2087054597)⟩,
  ⟨nat_lit 128, nat_lit 88, nat_lit 8, (-1845032646), 1508062261, 783507658, 3375108223, 2843760375, (-2979568746)⟩,
  ⟨nat_lit 128, nat_lit 96, nat_lit 8, (-2784985635), 2229797503, 1344381718, 2261603141, 3964219874, (-3554691446)⟩,
  ⟨nat_lit 128, nat_lit 104, nat_lit 8, (-2718082539), 1588982596, 909473914, 2726366437, 4032546794, (-2813961813)⟩,
  ⟨nat_lit 128, nat_lit 112, nat_lit 16, (-1186470812), 1181945473, 7000679983, (-1066332788), (-71458691), (-1042538264)⟩,
  ⟨nat_lit 136, nat_lit 80, nat_lit 8, (-1059450370), 257346292, 1028774160, 4498842303, 1580836985, (-1523600041)⟩,
  ⟨nat_lit 136, nat_lit 88, nat_lit 8, (-1237015227), 907830593, 223338404, 4023260385, 2167813103, (-2395538667)⟩,
  ⟨nat_lit 136, nat_lit 96, nat_lit 8, (-1178978726), 396263051, (-253956540), 3979725932, 2210707860, (-1523104474)⟩,
  ⟨nat_lit 136, nat_lit 104, nat_lit 8, (-994328532), (-37813735), (-1005090457), 3937795560, 2194830835, (-874262510)⟩,
  ⟨nat_lit 144, nat_lit 32, nat_lit 16, 313669278, (-126042019), 1988231244, 3037918553, (-1501637164), 367932452⟩,
  ⟨nat_lit 144, nat_lit 48, nat_lit 16, (-10065498), (-593828503), 750586056, 2536121290, 29224783, 990878558⟩
]
def smallRawCells02 : List RawCell := [
  ⟨nat_lit 144, nat_lit 64, nat_lit 16, (-117039711), (-526841807), 938437728, 2167102018, 120903799, 783281227⟩,
  ⟨nat_lit 144, nat_lit 80, nat_lit 8, 233723407, (-1561740405), (-140721249), 6442203184, 23928888, 552024521⟩,
  ⟨nat_lit 144, nat_lit 88, nat_lit 8, 94682822, (-1164007957), (-614901160), 5391551831, 436079391, 283287100⟩,
  ⟨nat_lit 144, nat_lit 96, nat_lit 8, 6478811, (-986659470), (-833524582), 4855593619, 635935742, 241150557⟩,
  ⟨nat_lit 144, nat_lit 104, nat_lit 8, (-23502376), (-1038258391), (-526751182), 3695300255, 586257707, 700986598⟩,
  ⟨nat_lit 144, nat_lit 112, nat_lit 8, (-672047865), 41261785, 5425609894, (-79644055), (-386797423), 327820457⟩,
  ⟨nat_lit 144, nat_lit 120, nat_lit 8, 38212579, (-539599986), 2734502372, 5038202466, (-521349718), (-489687729)⟩,
  ⟨nat_lit 152, nat_lit 80, nat_lit 8, 675205818, (-1143689230), (-810997104), 6078172840, (-413595601), 35708912⟩,
  ⟨nat_lit 152, nat_lit 88, nat_lit 8, 799203946, (-1893566533), (-1142229666), 6228514649, (-482013387), 1141960011⟩,
  ⟨nat_lit 152, nat_lit 96, nat_lit 8, 481408075, (-649104048), (-1326696214), 4195036852, 81511862, (-25249477)⟩,
  ⟨nat_lit 152, nat_lit 104, nat_lit 8, 692504621, (-1317993541), 747274585, 2829084810, (-963469353), 1477458567⟩,
  ⟨nat_lit 152, nat_lit 112, nat_lit 8, 396846429, (-569647624), (-260741835), 5118615424, (-180737535), (-402771310)⟩,
  ⟨nat_lit 152, nat_lit 120, nat_lit 8, (-190597606), (-161419491), (-270542653), 4747869788, 688027694, (-886081729)⟩,
  ⟨nat_lit 160, nat_lit 32, nat_lit 16, 440230992, (-3179712705), 1649499200, 6869680575, (-1570951619), 4009913214⟩
]
def smallRawCells03 : List RawCell := [
  ⟨nat_lit 160, nat_lit 48, nat_lit 16, (-335272901), (-1537633795), 1283230978, 4064596980, 337641635, 1869822281⟩,
  ⟨nat_lit 160, nat_lit 64, nat_lit 16, (-295124425), (-287547055), 1199168101, 1847744077, 305943683, 518313820⟩,
  ⟨nat_lit 160, nat_lit 80, nat_lit 8, 686488232, (-1850634966), (-795458265), 6998844214, (-436439054), 797122035⟩,
  ⟨nat_lit 160, nat_lit 88, nat_lit 8, 314722551, (-2057272458), (-358591657), 6548869534, (-11470542), 1268785505⟩,
  ⟨nat_lit 160, nat_lit 96, nat_lit 4, 664084765, (-1627589207), (-2353249585), 6348355691, 198993011, 625640076⟩,
  ⟨nat_lit 160, nat_lit 100, nat_lit 4, 799546702, (-2281074346), (-2046939712), 5678021192, (-151349958), 1938539036⟩,
  ⟨nat_lit 160, nat_lit 104, nat_lit 8, 1008456712, (-3119886487), (-1143952001), 6777844358, (-813797042), 2870555146⟩,
  ⟨nat_lit 160, nat_lit 112, nat_lit 8, 640344536, (-1166702975), (-716895783), 6090093117, (-398521930), 172889123⟩,
  ⟨nat_lit 160, nat_lit 120, nat_lit 8, 78364537, (-182944022), (-784185898), 4872331321, 448326150, (-888935496)⟩,
  ⟨nat_lit 160, nat_lit 128, nat_lit 8, (-2056345375), 1999884392, 711769994, 2360599686, 3089940748, (-3286216646)⟩,
  ⟨nat_lit 160, nat_lit 136, nat_lit 8, (-2225599657), 1054210489, 4483193248, (-867171588), 2267863711, (-1029677889)⟩,
  ⟨nat_lit 160, nat_lit 144, nat_lit 16, (-1194329971), 525967852, 6809023972, (-1646206365), 341485008, (-171521290)⟩,
  ⟨nat_lit 164, nat_lit 96, nat_lit 4, 42815515, 541241626, (-1253653035), 2711817801, 766416054, (-1430084981)⟩,
  ⟨nat_lit 164, nat_lit 100, nat_lit 4, 309491848, (-1879194128), (-507840721), 4796544690, 51461506, 1645695938⟩
]
def smallRawCells04 : List RawCell := [
  ⟨nat_lit 168, nat_lit 80, nat_lit 8, (-540028490), (-880655041), 1099775141, 5377807370, 790201133, (-123064570)⟩,
  ⟨nat_lit 168, nat_lit 88, nat_lit 8, (-1474329797), 3272040062, 2392611316, (-1545583582), 1796760383, (-4175948638)⟩,
  ⟨nat_lit 168, nat_lit 96, nat_lit 8, (-1235929217), 1783342502, 809291364, 429535342, 2009378661, (-2527105822)⟩,
  ⟨nat_lit 168, nat_lit 104, nat_lit 8, (-737305638), (-488031708), 1634618249, 2366690123, 908028539, 358304659⟩,
  ⟨nat_lit 168, nat_lit 112, nat_lit 8, (-774040215), (-310878544), 1365352571, 3816674582, 1051515641, (-387884869)⟩,
  ⟨nat_lit 168, nat_lit 120, nat_lit 8, (-910416297), 92001300, 1698467831, 2758536397, 1151295353, (-661407674)⟩,
  ⟨nat_lit 168, nat_lit 128, nat_lit 8, (-1018111103), 198358308, (-364502334), 3915299027, 1904629602, (-1147802664)⟩,
  ⟨nat_lit 168, nat_lit 136, nat_lit 8, (-1364842192), (-17921299), 2313512523, 1477688183, 1647079547, (-142902914)⟩,
  ⟨nat_lit 176, nat_lit 32, nat_lit 16, 139595816, (-540858762), 1303307725, 2374368896, (-655885684), 1237152493⟩,
  ⟨nat_lit 176, nat_lit 48, nat_lit 16, (-56502478), (-494365980), 800920641, 2831455454, 110770380, 476758680⟩,
  ⟨nat_lit 176, nat_lit 64, nat_lit 16, (-356041754), 576845052, 1270076653, 800671747, 424852912, (-684014816)⟩,
  ⟨nat_lit 176, nat_lit 80, nat_lit 16, (-232115044), (-53107716), 739074384, 2503650840, 442895935, (-391222312)⟩,
  ⟨nat_lit 176, nat_lit 96, nat_lit 8, 330604298, (-682917521), (-278281022), 3316845567, (-122464093), 361043845⟩,
  ⟨nat_lit 176, nat_lit 104, nat_lit 8, 352575388, (-753493155), 848187813, 2287878071, (-524460876), 802867818⟩
]
def smallRawCells05 : List RawCell := [
  ⟨nat_lit 176, nat_lit 112, nat_lit 16, (-334198047), 18566067, 973658291, 2168081483, 527692830, (-396363387)⟩,
  ⟨nat_lit 176, nat_lit 128, nat_lit 16, (-351219154), 23573855, 590940203, 2335453966, 663507597, (-452899006)⟩,
  ⟨nat_lit 176, nat_lit 144, nat_lit 16, (-310483051), (-78712723), 776693060, 2891670870, 541728473, (-424243783)⟩,
  ⟨nat_lit 184, nat_lit 96, nat_lit 8, 163481338, 589453073, (-485053919), 1225981708, 230978057, (-984231926)⟩,
  ⟨nat_lit 184, nat_lit 104, nat_lit 8, 360634454, (-233332883), (-167006244), 1674098723, (-210647032), 187555434⟩,
  ⟨nat_lit 192, nat_lit 160, nat_lit 16, (-139470153), 32635023, 564178860, 2844802433, 346035875, (-571510273)⟩,
  ⟨nat_lit 192, nat_lit 176, nat_lit 16, 119462255, (-21425215), 126814153, 2154721636, 73718742, (-319020837)⟩,
  ⟨nat_lit 208, nat_lit 160, nat_lit 16, (-373808677), 178257907, 1121526389, 1853584905, 554684809, (-571933594)⟩,
  ⟨nat_lit 208, nat_lit 176, nat_lit 16, (-556854177), 1095353203, 1437073724, (-15609534), 749119551, (-1480231425)⟩
]
def smallRawCellShards : List (List RawCell) := [smallRawCells00, smallRawCells01, smallRawCells02, smallRawCells03, smallRawCells04, smallRawCells05]
def smallRawCells : List RawCell := smallRawCellShards.flatten
def smallCellBST : NatBST := (NatBST.node (nat_lit 152112008) (NatBST.node (nat_lit 128096008) (NatBST.node (nat_lit 96080016) (NatBST.node (nat_lit 80048016) (NatBST.node (nat_lit 64064016) (NatBST.node (nat_lit 64048016) (NatBST.node (nat_lit 64032016) NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node (nat_lit 80032016) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 96048016) (NatBST.node (nat_lit 96032016) (NatBST.node (nat_lit 80064016) NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node (nat_lit 96064016) NatBST.empty NatBST.empty))) (NatBST.node (nat_lit 128032016) (NatBST.node (nat_lit 112064016) (NatBST.node (nat_lit 112048016) (NatBST.node (nat_lit 112032016) NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node (nat_lit 112080016) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 128080008) (NatBST.node (nat_lit 128064016) (NatBST.node (nat_lit 128048016) NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node (nat_lit 128088008) NatBST.empty NatBST.empty)))) (NatBST.node (nat_lit 144080008) (NatBST.node (nat_lit 136096008) (NatBST.node (nat_lit 136080008) (NatBST.node (nat_lit 128112016) (NatBST.node (nat_lit 128104008) NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node (nat_lit 136088008) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 144048016) (NatBST.node (nat_lit 144032016) (NatBST.node (nat_lit 136104008) NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node (nat_lit 144064016) NatBST.empty NatBST.empty))) (NatBST.node (nat_lit 144120008) (NatBST.node (nat_lit 144104008) (NatBST.node (nat_lit 144096008) (NatBST.node (nat_lit 144088008) NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node (nat_lit 144112008) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 152096008) (NatBST.node (nat_lit 152088008) (NatBST.node (nat_lit 152080008) NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node (nat_lit 152104008) NatBST.empty NatBST.empty))))) (NatBST.node (nat_lit 168104008) (NatBST.node (nat_lit 160112008) (NatBST.node (nat_lit 160080008) (NatBST.node (nat_lit 160048016) (NatBST.node (nat_lit 160032016) (NatBST.node (nat_lit 152120008) NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node (nat_lit 160064016) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 160100004) (NatBST.node (nat_lit 160096004) (NatBST.node (nat_lit 160088008) NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node (nat_lit 160104008) NatBST.empty NatBST.empty))) (NatBST.node (nat_lit 164096004) (NatBST.node (nat_lit 160136008) (NatBST.node (nat_lit 160128008) (NatBST.node (nat_lit 160120008) NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node (nat_lit 160144016) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 168088008) (NatBST.node (nat_lit 168080008) (NatBST.node (nat_lit 164100004) NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node (nat_lit 168096008) NatBST.empty NatBST.empty)))) (NatBST.node (nat_lit 176104008) (NatBST.node (nat_lit 176032016) (NatBST.node (nat_lit 168128008) (NatBST.node (nat_lit 168120008) (NatBST.node (nat_lit 168112008) NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node (nat_lit 168136008) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 176080016) (NatBST.node (nat_lit 176064016) (NatBST.node (nat_lit 176048016) NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node (nat_lit 176096008) NatBST.empty NatBST.empty))) (NatBST.node (nat_lit 184104008) (NatBST.node (nat_lit 176144016) (NatBST.node (nat_lit 176128016) (NatBST.node (nat_lit 176112016) NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node (nat_lit 184096008) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 208160016) (NatBST.node (nat_lit 192176016) (NatBST.node (nat_lit 192160016) NatBST.empty NatBST.empty) NatBST.empty) (NatBST.node (nat_lit 208176016) NatBST.empty NatBST.empty))))))
theorem smallCells_sorted : checkCellsSorted smallRawCells (nat_lit 0) = true := by decide +kernel
theorem smallCellBST_eq : listNatEq (smallCellBST.toListAcc []) (smallRawCells.map fun r => cellKeyNat r.a r.b r.h) = true := by decide +kernel
theorem smallCover_ok : checkSmallCover smallCellBST = true := by decide +kernel

end UL.Proof_clm_v4
