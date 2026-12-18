import UL.Proof.clm_v4.Core
set_option autoImplicit false
set_option maxHeartbeats 8000000

namespace UL.Proof_clm_v4

def bankRawCells00 : List RawCell := [
  ⟨nat_lit 192, nat_lit 32, nat_lit 32, (-250035929), (-603459819), 1068920377, 1992445547, 146102184, 1322805155⟩,
  ⟨nat_lit 192, nat_lit 64, nat_lit 16, (-1010886318), 579954284, 1802101878, 650361935, 1088512207, (-311161397)⟩,
  ⟨nat_lit 192, nat_lit 80, nat_lit 16, 392917330, (-1033057320), (-503805216), 3332208863, (-182124171), 987121271⟩,
  ⟨nat_lit 192, nat_lit 96, nat_lit 8, 273365840, (-864252037), (-1385040153), 3304672357, 311229757, 707441674⟩,
  ⟨nat_lit 192, nat_lit 104, nat_lit 4, (-2813072055), 1242163721, 3682035424, (-1615559606), 3152359658, (-785401617)⟩,
  ⟨nat_lit 192, nat_lit 108, nat_lit 4, 462403617, (-442677867), 1572087742, 2539109058, (-927379794), 359382177⟩,
  ⟨nat_lit 192, nat_lit 112, nat_lit 4, 1344258828, (-1064723532), (-3913851649), 9242329562, (-467372644), (-846119161)⟩,
  ⟨nat_lit 192, nat_lit 116, nat_lit 4, 1075118875, (-858294564), (-4191124756), 8740078285, (-18409015), (-964358277)⟩,
  ⟨nat_lit 192, nat_lit 120, nat_lit 4, (-2637701977), 2566466641, 87239380, 3277450041, 3933478776, (-4173143167)⟩,
  ⟨nat_lit 192, nat_lit 124, nat_lit 4, (-344499400), (-1155272472), (-2236964568), 6669469143, 1404041682, 26872586⟩,
  ⟨nat_lit 192, nat_lit 128, nat_lit 8, (-2780570023), 2081275132, 1250179681, 1805467318, 3800625837, (-3089607407)⟩,
  ⟨nat_lit 192, nat_lit 136, nat_lit 8, (-1707447364), 434612873, 1536695631, 1810436610, 2252468682, (-825565335)⟩,
  ⟨nat_lit 192, nat_lit 144, nat_lit 16, (-1900693809), 1006973386, 5093809342, (-136964174), 1651409286, (-1123852695)⟩,
  ⟨nat_lit 192, nat_lit 160, nat_lit 16, 305035214, (-510378400), 1439368321, 3061558582, (-429335914), 149853307⟩,
  ⟨nat_lit 192, nat_lit 176, nat_lit 16, 1456570042, (-563569361), 3411513005, 1192360837, (-2255800558), 578291230⟩
]
def bankRawCells01 : List RawCell := [
  ⟨nat_lit 196, nat_lit 104, nat_lit 4, (-3589686642), 2961478545, 4864666438, (-4083794609), 3923067796, (-2511133818)⟩,
  ⟨nat_lit 196, nat_lit 108, nat_lit 4, 353023948, (-762094227), (-607177806), 4655937352, (-97125636), 157372688⟩,
  ⟨nat_lit 196, nat_lit 112, nat_lit 4, 291225902, (-1124059716), (-2551917392), 8891811366, 591045908, (-631645356)⟩,
  ⟨nat_lit 196, nat_lit 116, nat_lit 4, (-803403395), 265066226, (-2497267250), 7789815685, 2118980942, (-2262211264)⟩,
  ⟨nat_lit 196, nat_lit 120, nat_lit 4, (-1387265223), 650927275, (-1585708527), 5612542623, 2670106933, (-2173320820)⟩,
  ⟨nat_lit 196, nat_lit 124, nat_lit 4, (-1619697768), 828898082, (-971999358), 4501567216, 2817701555, (-2117986916)⟩,
  ⟨nat_lit 200, nat_lit 96, nat_lit 8, (-1264803644), 933819864, 1028826505, 411968083, 1779311486, (-1003955099)⟩,
  ⟨nat_lit 200, nat_lit 104, nat_lit 8, (-1186020351), 1030056914, 2762416168, 481719189, 1085478848, (-1147613028)⟩,
  ⟨nat_lit 200, nat_lit 112, nat_lit 8, (-1260095255), 1261717490, 369677699, 4071453109, 1927895824, (-2590811530)⟩,
  ⟨nat_lit 200, nat_lit 120, nat_lit 8, (-866344847), 252474386, (-471743217), 4853859788, 1609779384, (-1378061173)⟩,
  ⟨nat_lit 200, nat_lit 128, nat_lit 8, (-566292548), (-176851875), (-1036998627), 3741694622, 1351254947, (-489291302)⟩,
  ⟨nat_lit 200, nat_lit 136, nat_lit 8, (-490891775), (-274719506), 379764128, 2331176453, 888728554, 7851466⟩,
  ⟨nat_lit 208, nat_lit 64, nat_lit 16, (-282261857), (-259515422), 810762622, 1912646331, 359002271, 416113415⟩,
  ⟨nat_lit 208, nat_lit 80, nat_lit 16, (-301479283), (-611700629), 632320733, 2874736259, 466190134, 500680161⟩,
  ⟨nat_lit 208, nat_lit 96, nat_lit 16, (-498465591), 207206020, 1258585129, 1398590495, 561788231, (-259407645)⟩
]
def bankRawCells02 : List RawCell := [
  ⟨nat_lit 208, nat_lit 112, nat_lit 8, (-726882369), 368865646, (-548378280), 4939895197, 1443187287, (-1581988087)⟩,
  ⟨nat_lit 208, nat_lit 120, nat_lit 8, (-1537817128), 941306128, (-318177979), 4371362999, 2529391122, (-2237616966)⟩,
  ⟨nat_lit 208, nat_lit 128, nat_lit 8, (-737525965), (-45119456), (-1507052532), 3993127642, 1706095613, (-733169952)⟩,
  ⟨nat_lit 208, nat_lit 136, nat_lit 8, (-601723003), (-116547605), (-325940249), 2403375306, 1217936673, (-229343440)⟩,
  ⟨nat_lit 208, nat_lit 144, nat_lit 16, (-803988860), 131518670, 3570331534, 720542966, 535900406, (-158551102)⟩,
  ⟨nat_lit 208, nat_lit 160, nat_lit 16, (-357113191), (-365532171), 2270046669, 2209136845, 232238807, 171599488⟩,
  ⟨nat_lit 208, nat_lit 176, nat_lit 16, 608172962, (-938704928), (-1320936044), 4193047373, (-288866090), 515979319⟩,
  ⟨nat_lit 216, nat_lit 112, nat_lit 8, 163086660, (-717574321), (-1960845654), 6355433000, 552206367, (-407796885)⟩,
  ⟨nat_lit 216, nat_lit 120, nat_lit 8, 24203831, (-784657272), (-3035876198), 6844421994, 1031260766, (-439851898)⟩,
  ⟨nat_lit 216, nat_lit 128, nat_lit 8, (-1009905626), 332956371, (-998972020), 3158018227, 1957385197, (-1046840142)⟩,
  ⟨nat_lit 216, nat_lit 136, nat_lit 8, (-637067323), (-20761939), 49954631, 2213545660, 1176066845, (-319066907)⟩,
  ⟨nat_lit 224, nat_lit 32, nat_lit 32, (-39835733), (-1119488101), 630453419, 2813958924, 8270658, 1791422934⟩,
  ⟨nat_lit 224, nat_lit 64, nat_lit 32, (-479079228), 205171376, 885083465, 1765475766, 655118371, (-395673669)⟩,
  ⟨nat_lit 224, nat_lit 96, nat_lit 16, (-824326459), (-438666673), 1521268286, 2795657194, 984323676, 238307176⟩,
  ⟨nat_lit 224, nat_lit 112, nat_lit 16, 80633261, (-704155735), (-1165873255), 4478699311, 447097299, 96216575⟩
]
def bankRawCells03 : List RawCell := [
  ⟨nat_lit 224, nat_lit 128, nat_lit 8, (-1623752505), 464941942, 1520434422, 1636593391, 2147787143, (-809098345)⟩,
  ⟨nat_lit 224, nat_lit 136, nat_lit 8, (-2080250952), 285060989, 2134760700, 1980391791, 2674307374, (-685099031)⟩,
  ⟨nat_lit 224, nat_lit 144, nat_lit 16, (-1733131026), 484596748, 4199605720, 688730551, 1682005744, (-649841418)⟩,
  ⟨nat_lit 224, nat_lit 160, nat_lit 16, (-130693074), (-508595605), 1969919958, 2307820023, (-8438834), 342852108⟩,
  ⟨nat_lit 224, nat_lit 176, nat_lit 16, (-82061974), (-232117602), 956022994, 1859918428, 156550881, 54936323⟩,
  ⟨nat_lit 224, nat_lit 192, nat_lit 32, (-995419323), 178693472, 3179510404, 663705474, 965243755, (-270030999)⟩,
  ⟨nat_lit 232, nat_lit 128, nat_lit 8, (-1114428426), (-132286626), 382731728, 3058158536, 1719605056, (-332300735)⟩,
  ⟨nat_lit 232, nat_lit 136, nat_lit 8, (-553827823), (-721382628), 2741971319, 2288808749, 345099932, 686892712⟩,
  ⟨nat_lit 240, nat_lit 96, nat_lit 16, (-321728999), (-249621911), 741531095, 2409868705, 468262142, 58479688⟩,
  ⟨nat_lit 240, nat_lit 112, nat_lit 16, (-275405709), (-535244901), 892267292, 3106052115, 364120572, 263475248⟩,
  ⟨nat_lit 240, nat_lit 128, nat_lit 16, (-383153512), (-273716335), 764735145, 2830787612, 558593010, (-62619800)⟩,
  ⟨nat_lit 240, nat_lit 144, nat_lit 16, (-565034753), (-117303115), 697925514, 2674586067, 837795919, (-255262026)⟩,
  ⟨nat_lit 240, nat_lit 160, nat_lit 16, (-825452361), (-37361069), 982129549, 2633783505, 1134902489, (-353986523)⟩,
  ⟨nat_lit 240, nat_lit 176, nat_lit 16, 41247746, (-533355396), 1533502620, 1698414197, (-145001306), 505935977⟩,
  ⟨nat_lit 256, nat_lit 32, nat_lit 32, 20847609, (-1122063612), 460553966, 3387011008, (-30568287), 1543390798⟩
]
def bankRawCells04 : List RawCell := [
  ⟨nat_lit 256, nat_lit 64, nat_lit 32, (-435998415), 164314935, 1022749383, 1335575910, 555538757, (-231084964)⟩,
  ⟨nat_lit 256, nat_lit 96, nat_lit 16, (-685388556), (-636900903), 1415929151, 3163410535, 838787680, 428604534⟩,
  ⟨nat_lit 256, nat_lit 112, nat_lit 16, 182869716, (-948552866), 220248516, 3757190689, (-145667290), 709735988⟩,
  ⟨nat_lit 256, nat_lit 128, nat_lit 16, (-867575076), (-129113054), 1711016762, 2534648121, 1036889841, (-203934741)⟩,
  ⟨nat_lit 256, nat_lit 144, nat_lit 16, 109987940, (-764298209), (-158991595), 3440593830, 62008747, 498202228⟩,
  ⟨nat_lit 256, nat_lit 160, nat_lit 16, (-1002561686), 111737981, 1297665813, 2289000921, 1316334586, (-488508845)⟩,
  ⟨nat_lit 256, nat_lit 176, nat_lit 16, (-387485132), (-154291522), 1500188641, 1685084489, 433309639, (-1109615)⟩,
  ⟨nat_lit 256, nat_lit 192, nat_lit 16, (-621320115), (-85674266), 1973693676, 1469643272, 661563748, (-51609494)⟩,
  ⟨nat_lit 256, nat_lit 208, nat_lit 16, 49169511, (-223714069), 486485172, 1863660024, 32497838, 68316578⟩,
  ⟨nat_lit 256, nat_lit 224, nat_lit 32, (-962181518), 294291228, 2112982972, 1007962722, 1105462194, (-475420974)⟩,
  ⟨nat_lit 272, nat_lit 96, nat_lit 16, (-207591981), (-535000440), 574922192, 3119567185, 343879109, 278778786⟩,
  ⟨nat_lit 272, nat_lit 112, nat_lit 16, (-213826543), (-483316212), 917345520, 2764087998, 266377500, 269079072⟩,
  ⟨nat_lit 272, nat_lit 128, nat_lit 16, (-312229187), (-201495540), 756159817, 2410758471, 458816526, (-75183266)⟩,
  ⟨nat_lit 272, nat_lit 144, nat_lit 16, (-303773018), (-314627111), 732446967, 2287146802, 451794373, 114402778⟩,
  ⟨nat_lit 272, nat_lit 160, nat_lit 16, (-352182264), (-171915520), 864325286, 2004851359, 491866928, (-29289579)⟩
]
def bankRawCells05 : List RawCell := [
  ⟨nat_lit 272, nat_lit 176, nat_lit 16, (-340937304), (-106670901), 811917877, 1817721567, 486972708, (-83056686)⟩,
  ⟨nat_lit 272, nat_lit 192, nat_lit 16, (-550290752), (-87117354), 1312588794, 1714693226, 683318336, (-90621889)⟩,
  ⟨nat_lit 272, nat_lit 208, nat_lit 16, (-498393022), 217728184, 1534614395, 847556913, 575945206, (-348380598)⟩,
  ⟨nat_lit 288, nat_lit 32, nat_lit 32, 2897382, (-701247503), 494484057, 2733247387, (-11810283), 1007050186⟩,
  ⟨nat_lit 288, nat_lit 64, nat_lit 32, (-245027752), (-229921945), 841916679, 1763011196, 315557228, 228275658⟩,
  ⟨nat_lit 288, nat_lit 96, nat_lit 32, (-257402000), (-301336465), 733925771, 2107457300, 376921910, 167542168⟩,
  ⟨nat_lit 288, nat_lit 128, nat_lit 16, 165819220, (-711411867), (-177915486), 3331832576, (-38441368), 467458279⟩,
  ⟨nat_lit 288, nat_lit 144, nat_lit 16, 150390196, (-742595470), 80019665, 2837495324, (-72130866), 621879582⟩,
  ⟨nat_lit 288, nat_lit 160, nat_lit 16, (-357661858), (-220682274), 979050872, 1987528731, 475738155, 43296333⟩,
  ⟨nat_lit 288, nat_lit 176, nat_lit 16, (-566684323), (-36884804), 1416526738, 1471001727, 686876276, (-114955838)⟩,
  ⟨nat_lit 288, nat_lit 192, nat_lit 16, (-495880276), (-53636171), 1232498285, 1559674989, 623135365, (-108518525)⟩,
  ⟨nat_lit 288, nat_lit 208, nat_lit 16, (-246769489), (-130798262), 1160869844, 1414522286, 297827020, 27206372⟩,
  ⟨nat_lit 288, nat_lit 224, nat_lit 32, (-477107470), 215184336, 1215245945, 1171822919, 598802714, (-395952267)⟩,
  ⟨nat_lit 288, nat_lit 256, nat_lit 32, (-474442534), 102631036, 1251888224, 1430788312, 589721394, (-276691977)⟩,
  ⟨nat_lit 304, nat_lit 128, nat_lit 16, (-276174830), (-150156774), 777957786, 2010613006, 401817123, (-70226504)⟩
]
def bankRawCells06 : List RawCell := [
  ⟨nat_lit 304, nat_lit 144, nat_lit 16, (-291948002), (-212718855), 908837441, 1709133082, 395718552, 88450878⟩,
  ⟨nat_lit 304, nat_lit 160, nat_lit 16, (-315647505), (-135823698), 961287664, 1528510787, 419780643, 12626237⟩,
  ⟨nat_lit 304, nat_lit 176, nat_lit 16, (-332906973), (-75469842), 939704138, 1480587547, 448733848, (-64206686)⟩,
  ⟨nat_lit 304, nat_lit 192, nat_lit 16, (-356113026), (-69748014), 1036537290, 1264950948, 463130176, (-31674206)⟩,
  ⟨nat_lit 304, nat_lit 208, nat_lit 16, (-416303070), 193787364, 1142196556, 835472574, 528177136, (-318919534)⟩,
  ⟨nat_lit 320, nat_lit 32, nat_lit 32, 10292288, (-460036573), 489351682, 2292118098, (-24810635), 691903172⟩,
  ⟨nat_lit 320, nat_lit 64, nat_lit 32, (-71806408), (-553182636), 533554689, 2476213463, 126023672, 517706323⟩,
  ⟨nat_lit 320, nat_lit 96, nat_lit 32, (-210023511), (-241993168), 737760573, 1950262676, 308716749, 90705910⟩,
  ⟨nat_lit 320, nat_lit 128, nat_lit 16, 52898506, (-574701070), 73572833, 2797912483, 56452958, 400289197⟩,
  ⟨nat_lit 320, nat_lit 144, nat_lit 16, 46328679, (-546234043), 748888003, 2126069981, (-77631864), 500606133⟩,
  ⟨nat_lit 320, nat_lit 160, nat_lit 16, (-214807946), (-139864725), 744439005, 1508688776, 314474194, 22253131⟩,
  ⟨nat_lit 320, nat_lit 176, nat_lit 16, (-218482295), (-135359742), 767074343, 1498960955, 315525560, 18183676⟩,
  ⟨nat_lit 320, nat_lit 192, nat_lit 32, (-311595552), 1746317, 830185067, 1090088340, 438966205, (-101831099)⟩,
  ⟨nat_lit 320, nat_lit 224, nat_lit 32, (-387539772), 216316685, 1180277433, 701098168, 485207847, (-331644100)⟩,
  ⟨nat_lit 320, nat_lit 256, nat_lit 32, (-370911552), 66694666, 1121381122, 839995178, 471556629, (-146937862)⟩
]
def bankRawCells07 : List RawCell := [
  ⟨nat_lit 320, nat_lit 288, nat_lit 32, (-420196018), 103720084, 261438564, 1690594293, 643757552, (-305178153)⟩,
  ⟨nat_lit 336, nat_lit 128, nat_lit 16, (-166996836), (-96869773), 629312654, 1602798351, 268996794, (-69032935)⟩,
  ⟨nat_lit 336, nat_lit 144, nat_lit 16, (-165772594), (-197651943), 710113925, 1328433598, 249080038, 141888619⟩,
  ⟨nat_lit 336, nat_lit 160, nat_lit 16, (-169527135), (-189723083), 696586203, 1304707464, 257649279, 134401505⟩,
  ⟨nat_lit 336, nat_lit 176, nat_lit 16, (-203060458), (-143028293), 814445988, 1259162331, 284492759, 74497498⟩,
  ⟨nat_lit 352, nat_lit 32, nat_lit 32, 16839913, (-367087903), 506746684, 2094907808, (-45659896), 557660913⟩,
  ⟨nat_lit 352, nat_lit 64, nat_lit 32, (-72661890), (-317456852), 488817873, 2164691560, 145284575, 170422973⟩,
  ⟨nat_lit 352, nat_lit 96, nat_lit 32, (-146886334), (-140230813), 627446132, 1592660203, 236140487, 3392786⟩,
  ⟨nat_lit 352, nat_lit 128, nat_lit 32, (-207979827), 93228816, 784878743, 774609522, 296976449, (-187103632)⟩,
  ⟨nat_lit 352, nat_lit 160, nat_lit 16, (-43970889), (-324492340), 399208480, 1582823176, 126239205, 283311630⟩,
  ⟨nat_lit 352, nat_lit 176, nat_lit 16, (-5707119), (-239120730), 315072607, 1482550602, 84534059, 175063978⟩,
  ⟨nat_lit 352, nat_lit 192, nat_lit 32, (-228209089), 18469691, 838383253, 797768391, 317048600, (-78455450)⟩,
  ⟨nat_lit 352, nat_lit 224, nat_lit 32, (-273410587), 112290753, 894218191, 799561573, 371165450, (-209430121)⟩,
  ⟨nat_lit 352, nat_lit 256, nat_lit 32, (-284635853), 20945194, 949348207, 662657285, 377991700, (-59703159)⟩,
  ⟨nat_lit 352, nat_lit 288, nat_lit 32, (-349139887), 173350572, 439363928, 1228897747, 527793309, (-340112613)⟩
]
def bankRawCells08 : List RawCell := [
  ⟨nat_lit 368, nat_lit 160, nat_lit 16, (-175896234), (-63048576), 775376751, 871880126, 251783694, 26288133⟩,
  ⟨nat_lit 368, nat_lit 176, nat_lit 16, (-194454295), (-30982664), 803070790, 922260510, 274319601, (-30966262)⟩,
  ⟨nat_lit 384, nat_lit 32, nat_lit 32, 43040566, (-335923865), 438687966, 2105550452, (-70629989), 458449391⟩,
  ⟨nat_lit 384, nat_lit 64, nat_lit 32, (-309732944), 622827710, 1182191089, (-507050132), 373302636, (-763617606)⟩,
  ⟨nat_lit 384, nat_lit 96, nat_lit 32, (-111529402), (-158935663), 622113107, 1441812124, 180051028, 63976073⟩,
  ⟨nat_lit 384, nat_lit 128, nat_lit 32, (-191687674), 100727504, 850690765, 473463849, 260819108, (-150180923)⟩,
  ⟨nat_lit 384, nat_lit 160, nat_lit 32, (-160469636), (-69392312), 731914643, 894324092, 236419399, 30497434⟩,
  ⟨nat_lit 384, nat_lit 192, nat_lit 32, (-183056744), (-77614490), 784051305, 960266077, 260172497, 33669218⟩,
  ⟨nat_lit 384, nat_lit 224, nat_lit 32, (-244827839), 147128084, 883489091, 587830771, 332775652, (-229650378)⟩,
  ⟨nat_lit 384, nat_lit 256, nat_lit 32, (-269497607), 84449856, 540128660, 1113983219, 413823586, (-214370502)⟩,
  ⟨nat_lit 384, nat_lit 288, nat_lit 32, (-301259341), 212668455, 824730297, 794929174, 416331417, (-340609402)⟩,
  ⟨nat_lit 416, nat_lit 32, nat_lit 32, 23997575, (-160159430), 514389155, 1667079221, (-57425811), 248655486⟩,
  ⟨nat_lit 416, nat_lit 64, nat_lit 32, (-134826805), 204372151, 1065190473, 327453395, 87137393, (-264282908)⟩,
  ⟨nat_lit 416, nat_lit 96, nat_lit 32, (-114219377), (-47674438), 722363524, 920994007, 161574306, (-8683321)⟩,
  ⟨nat_lit 416, nat_lit 128, nat_lit 32, (-161220278), 70677603, 839432083, 355425608, 216103853, (-86028371)⟩
]
def bankRawCells09 : List RawCell := [
  ⟨nat_lit 416, nat_lit 160, nat_lit 32, (-137345295), (-70203153), 699667099, 823886984, 206281127, 43879035⟩,
  ⟨nat_lit 416, nat_lit 192, nat_lit 32, (-162237192), (-68951859), 773732931, 898848507, 230771643, 31255846⟩,
  ⟨nat_lit 416, nat_lit 224, nat_lit 32, (-226232422), 131246714, 952476099, 513556309, 297390660, (-200853929)⟩,
  ⟨nat_lit 416, nat_lit 256, nat_lit 32, (-246252235), 218002113, 869589195, 648731662, 336414291, (-338972158)⟩,
  ⟨nat_lit 448, nat_lit 32, nat_lit 32, (-29801127), 43987809, 770440935, 911320283, (-34904802), 52500737⟩,
  ⟨nat_lit 448, nat_lit 64, nat_lit 32, (-39391561), (-95260568), 792283566, 908272199, (-15394225), 132886511⟩,
  ⟨nat_lit 448, nat_lit 96, nat_lit 32, (-131220964), 56801907, 882551907, 360234684, 154372969, (-63629390)⟩,
  ⟨nat_lit 448, nat_lit 128, nat_lit 32, (-171846844), 149063933, 893147877, 112962946, 224575808, (-173712681)⟩,
  ⟨nat_lit 448, nat_lit 160, nat_lit 32, (-149494864), 39294443, 777657039, 544083253, 211172888, (-79760085)⟩,
  ⟨nat_lit 448, nat_lit 192, nat_lit 32, (-160349741), 18610250, 752894075, 620531336, 232017569, (-56834873)⟩,
  ⟨nat_lit 448, nat_lit 224, nat_lit 32, (-167600564), 919543, 769538861, 898537255, 239558548, (-72749276)⟩,
  ⟨nat_lit 448, nat_lit 256, nat_lit 32, (-179625649), (-44117394), 671507810, 859000883, 269951656, (-671789)⟩,
  ⟨nat_lit 480, nat_lit 32, nat_lit 32, (-161314009), 336215305, 1236240826, (-175477747), 88581239, (-238016982)⟩,
  ⟨nat_lit 480, nat_lit 64, nat_lit 32, (-56605996), (-77044663), 833694080, 496882963, 97307, 234012208⟩,
  ⟨nat_lit 480, nat_lit 96, nat_lit 32, (-96301535), 11623658, 746914043, 571089690, 124862469, (-36873086)⟩
]
def bankRawCells10 : List RawCell := [
  ⟨nat_lit 480, nat_lit 128, nat_lit 32, (-141279365), 122721936, 825461152, 151474318, 188177031, (-141899485)⟩,
  ⟨nat_lit 480, nat_lit 160, nat_lit 32, (-122616229), 35239110, 679006325, 568788447, 186183023, (-78077282)⟩,
  ⟨nat_lit 480, nat_lit 192, nat_lit 32, (-133278463), 31877541, 640057150, 685653623, 209018641, (-90102216)⟩,
  ⟨nat_lit 480, nat_lit 224, nat_lit 32, (-178715538), 227702530, 856410494, 18814305, 244165430, (-287034812)⟩,
  ⟨nat_lit 480, nat_lit 256, nat_lit 32, (-190045519), 207509559, 709700328, (-110242575), 280473452, (-238573564)⟩,
  ⟨nat_lit 512, nat_lit 32, nat_lit 32, (-189038762), 365193473, 1347788773, (-300295960), 113922285, (-265499332)⟩,
  ⟨nat_lit 512, nat_lit 64, nat_lit 32, (-58248750), (-72304468), 887452068, 346194999, (-19811689), 287964277⟩,
  ⟨nat_lit 512, nat_lit 96, nat_lit 32, (-83644259), 86914789, 749072169, 183977236, 100853535, (-86621935)⟩,
  ⟨nat_lit 512, nat_lit 128, nat_lit 32, (-95528786), 84605871, 704792110, 188384923, 134574568, (-88909041)⟩,
  ⟨nat_lit 512, nat_lit 160, nat_lit 32, (-78640434), 12984470, 572959643, 629569528, 131928068, (-52403898)⟩,
  ⟨nat_lit 512, nat_lit 192, nat_lit 32, (-81223851), (-4936417), 527256633, 850036564, 143859437, (-57996739)⟩,
  ⟨nat_lit 512, nat_lit 224, nat_lit 32, (-96277480), 23365094, 589654527, 772280878, 157930142, (-87873162)⟩,
  ⟨nat_lit 544, nat_lit 32, nat_lit 32, (-168590268), 306433804, 1275255148, (-119266200), 87861339, (-213557864)⟩,
  ⟨nat_lit 544, nat_lit 64, nat_lit 32, (-203714343), 390258876, 891629148, 190827631, 299683166, (-683033271)⟩,
  ⟨nat_lit 544, nat_lit 96, nat_lit 32, (-42611456), 461944, 591293717, 480253832, 60090419, 4843019⟩
]
def bankRawCells11 : List RawCell := [
  ⟨nat_lit 544, nat_lit 128, nat_lit 32, (-73434910), 81305166, 595441812, 289680871, 118366566, (-108738046)⟩,
  ⟨nat_lit 544, nat_lit 160, nat_lit 32, (-53820918), (-6428806), 488547385, 717132515, 104688203, (-35099694)⟩,
  ⟨nat_lit 544, nat_lit 192, nat_lit 32, (-65055631), (-450951), 393472485, 771001464, 139209258, (-52458928)⟩,
  ⟨nat_lit 544, nat_lit 224, nat_lit 32, (-67157131), (-6252504), 480175814, 850157552, 127997653, (-52587298)⟩,
  ⟨nat_lit 576, nat_lit 32, nat_lit 32, (-150813393), 268391372, 1201631547, 41853642, 69467176, (-176048277)⟩,
  ⟨nat_lit 576, nat_lit 64, nat_lit 32, (-240912888), 551138237, 1546596398, (-1597152932), 203856766, (-550425862)⟩,
  ⟨nat_lit 576, nat_lit 96, nat_lit 32, (-57403949), 48757375, 615728597, 284293779, 84000160, (-47312371)⟩,
  ⟨nat_lit 576, nat_lit 128, nat_lit 32, (-68162385), 76057634, 602393273, 254657027, 108420632, (-95523719)⟩,
  ⟨nat_lit 576, nat_lit 160, nat_lit 32, (-47470969), (-8647280), 465766601, 746575286, 97735238, (-36757800)⟩,
  ⟨nat_lit 576, nat_lit 192, nat_lit 32, (-55560785), 607719, 456946836, 827466564, 112891194, (-63581704)⟩,
  ⟨nat_lit 576, nat_lit 224, nat_lit 32, (-69065790), 9362857, 614140891, 397411202, 111639684, (-11807121)⟩,
  ⟨nat_lit 608, nat_lit 32, nat_lit 32, (-154277383), 273935556, 1219637278, 13327962, 71938944, (-180086602)⟩,
  ⟨nat_lit 608, nat_lit 64, nat_lit 32, (-72085836), 101600642, 191887632, 1553708749, 211596743, (-450253862)⟩,
  ⟨nat_lit 608, nat_lit 96, nat_lit 32, (-70970598), 99269325, 671553929, 33709513, 99387934, (-94481972)⟩,
  ⟨nat_lit 608, nat_lit 128, nat_lit 32, (-69708828), 90996153, 625845976, 163510795, 107847526, (-109267995)⟩
]
def bankRawCells12 : List RawCell := [
  ⟨nat_lit 608, nat_lit 160, nat_lit 32, (-39774618), (-20839559), 445370387, 784355859, 87696732, (-21529936)⟩,
  ⟨nat_lit 608, nat_lit 192, nat_lit 32, (-48441549), (-15314456), 405752724, 887805535, 109147997, (-46187865)⟩,
  ⟨nat_lit 640, nat_lit 32, nat_lit 32, (-125409644), 211244237, 1093161043, 254143393, 38651693, (-123966821)⟩,
  ⟨nat_lit 640, nat_lit 64, nat_lit 32, (-26850729), 4923394, 647086602, 569093839, (-14927420), 38483521⟩,
  ⟨nat_lit 640, nat_lit 96, nat_lit 32, (-66743023), 90694729, 668390628, 34146810, 91910743, (-78276932)⟩,
  ⟨nat_lit 640, nat_lit 128, nat_lit 32, (-65809243), 89803888, 617860571, 166017680, 103595288, (-112246250)⟩,
  ⟨nat_lit 640, nat_lit 160, nat_lit 32, (-32513377), (-28851596), 408280747, 825135005, 81128659, (-13961594)⟩,
  ⟨nat_lit 640, nat_lit 192, nat_lit 32, (-48088275), 5505217, 482301404, 700091028, 96181452, (-51747969)⟩,
  ⟨nat_lit 672, nat_lit 32, nat_lit 32, (-20535812), 44147759, 579885050, 1067641733, (-61735418), 39512022⟩,
  ⟨nat_lit 672, nat_lit 64, nat_lit 32, (-32017619), (-15832625), 790238483, (-63514185), (-45952608), 261833441⟩,
  ⟨nat_lit 672, nat_lit 96, nat_lit 32, (-53671916), 64062761, 639247885, 93808628, 73322484, (-41818408)⟩,
  ⟨nat_lit 672, nat_lit 128, nat_lit 32, (-51440717), 58057856, 557986375, 314580093, 89063254, (-84788126)⟩,
  ⟨nat_lit 672, nat_lit 160, nat_lit 32, (-40840228), 13548745, 462727682, 634608355, 86854568, (-58579434)⟩,
  ⟨nat_lit 704, nat_lit 32, nat_lit 32, 37113088, (-44975834), 267342859, 1538288441, (-115848604), 130834605⟩,
  ⟨nat_lit 704, nat_lit 64, nat_lit 32, (-131371893), 257862574, 571483150, 446095566, 256342911, (-541604819)⟩
]
def bankRawCells13 : List RawCell := [
  ⟨nat_lit 704, nat_lit 96, nat_lit 32, (-59293554), 81277363, 649919481, 62985834, 83533459, (-73259981)⟩,
  ⟨nat_lit 704, nat_lit 128, nat_lit 32, (-72883660), 124784941, 683647062, (-53557685), 107809118, (-147286900)⟩,
  ⟨nat_lit 704, nat_lit 160, nat_lit 32, (-41080978), 25683256, 471136894, 582034169, 86291317, (-73605976)⟩,
  ⟨nat_lit 736, nat_lit 32, nat_lit 32, 49495189, (-73345769), 171779987, 1673076318, (-125102509), 152961414⟩,
  ⟨nat_lit 736, nat_lit 64, nat_lit 32, (-123732140), 218000648, 901316324, (-455189120), 155306130, (-221616327)⟩,
  ⟨nat_lit 736, nat_lit 96, nat_lit 32, (-58546595), 82937948, 706185338, (-85374570), 70573904, (-46550868)⟩,
  ⟨nat_lit 736, nat_lit 128, nat_lit 32, (-87348358), 164961110, 689355936, (-78580513), 137857856, (-228858690)⟩,
  ⟨nat_lit 736, nat_lit 160, nat_lit 32, (-55559256), 74952011, 609818502, 156778766, 90183342, (-94748499)⟩,
  ⟨nat_lit 768, nat_lit 32, nat_lit 32, (-37146438), 98944012, 621521088, 764285091, (-37267508), (-16301174)⟩,
  ⟨nat_lit 768, nat_lit 64, nat_lit 32, (-169120719), 316746386, 426319276, 720460844, 378768208, (-742721187)⟩,
  ⟨nat_lit 768, nat_lit 96, nat_lit 32, (-54338590), 73314614, 686634102, (-37401537), 65945400, (-36537620)⟩,
  ⟨nat_lit 768, nat_lit 128, nat_lit 32, (-48001619), 68856661, 556542195, 281998719, 86434239, (-112022964)⟩,
  ⟨nat_lit 800, nat_lit 32, nat_lit 32, (-124039907), 265313022, 1107414647, (-181481880), 54222698, (-184898600)⟩,
  ⟨nat_lit 800, nat_lit 64, nat_lit 32, (-34531629), 35661241, 657066836, 401796391, (-2161390), 13392928⟩,
  ⟨nat_lit 800, nat_lit 96, nat_lit 32, (-48635403), 62715310, 630432091, 93668922, 66679957, (-44204570)⟩
]
def bankRawCells14 : List RawCell := [
  ⟨nat_lit 800, nat_lit 128, nat_lit 32, (-59976756), 99994769, 630596614, 70723313, 96205630, (-133013004)⟩,
  ⟨nat_lit 832, nat_lit 32, nat_lit 32, (-123087401), 261618667, 1103892265, (-155603095), 52534132, (-182675872)⟩,
  ⟨nat_lit 832, nat_lit 64, nat_lit 32, (-8310263), (-20799877), 480049767, 675785688, (-15379070), 66806347⟩,
  ⟨nat_lit 832, nat_lit 96, nat_lit 32, (-46595888), 60241051, 565052029, 237883688, 76358856, (-70135056)⟩,
  ⟨nat_lit 832, nat_lit 128, nat_lit 32, (-50234557), 73491096, 667651381, (-44085694), 66960977, (-50537066)⟩,
  ⟨nat_lit 864, nat_lit 32, nat_lit 32, (-130945253), 265414005, 1156656661, (-232096187), 55769779, (-191867660)⟩,
  ⟨nat_lit 864, nat_lit 64, nat_lit 32, (-20031194), 4474186, 512449604, 479749543, 13575382, 34401314⟩,
  ⟨nat_lit 864, nat_lit 96, nat_lit 32, (-36792895), 40373915, 606138135, 136178137, 46374213, (-5370440)⟩,
  ⟨nat_lit 896, nat_lit 32, nat_lit 32, (-126700728), 257260510, 1144243295, (-196623209), 47655081, (-179477069)⟩,
  ⟨nat_lit 896, nat_lit 64, nat_lit 32, (-41968818), 54032085, 655409600, 195605159, 31596547, (-15033592)⟩,
  ⟨nat_lit 896, nat_lit 96, nat_lit 32, (-60330137), 99055678, 745020581, (-203535676), 72857811, (-72342332)⟩,
  ⟨nat_lit 928, nat_lit 32, nat_lit 32, (-75673597), 185546695, 813004778, 271777664, (-3909952), (-107639150)⟩,
  ⟨nat_lit 928, nat_lit 64, nat_lit 32, 22024951, (-87408430), 407389396, 683357704, (-76549542), 237708214⟩,
  ⟨nat_lit 928, nat_lit 96, nat_lit 32, (-34984992), 42378998, 521888851, 309686068, 61420486, (-50141302)⟩,
  ⟨nat_lit 960, nat_lit 32, nat_lit 32, (-7551413), 91425519, 337544519, 922190458, (-68661053), (-15465379)⟩
]
def bankRawCells15 : List RawCell := [
  ⟨nat_lit 960, nat_lit 64, nat_lit 32, (-324689209), 651238279, 2005493376, (-2734000623), 459669754, (-901485984)⟩,
  ⟨nat_lit 992, nat_lit 32, nat_lit 32, (-5654262), 92763870, 153810618, 1197694876, (-23946230), (-98104747)⟩,
  ⟨nat_lit 992, nat_lit 64, nat_lit 32, (-78482674), 156001746, 930152621, (-577289129), 71975586, (-120368349)⟩,
  ⟨nat_lit 1024, nat_lit 32, nat_lit 32, 157971390, (-112986974), (-783290200), 1859593937, (-150322394), 187100341⟩,
  ⟨nat_lit 1056, nat_lit 32, nat_lit 32, 6518674, 71760022, 338263991, 401308452, 8851008, 17620175⟩,
  ⟨nat_lit 1088, nat_lit 32, nat_lit 32, (-23212715), 73579538, 526224135, 385233127, 49734067, 16578637⟩
]
def bankRawCellShards : List (List RawCell) := [bankRawCells00, bankRawCells01, bankRawCells02, bankRawCells03, bankRawCells04, bankRawCells05, bankRawCells06, bankRawCells07, bankRawCells08, bankRawCells09, bankRawCells10, bankRawCells11, bankRawCells12, bankRawCells13, bankRawCells14, bankRawCells15]
def bankRawCells : List RawCell := bankRawCellShards.flatten
def bankCellBST : NatBST := (NatBST.node (nat_lit 352176016) (NatBST.node (nat_lit 240160016) (NatBST.node (nat_lit 208080016) (NatBST.node (nat_lit 192176016) (NatBST.node (nat_lit 192116004) (NatBST.node (nat_lit 192096008) (NatBST.node (nat_lit 192064016) (NatBST.node (nat_lit 192032032) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 192080016) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 192108004) (NatBST.node (nat_lit 192104004) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 192112004) NatBST.empty NatBST.empty))) (NatBST.node (nat_lit 192136008) (NatBST.node (nat_lit 192124004) (NatBST.node (nat_lit 192120004) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 192128008) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 192160016) (NatBST.node (nat_lit 192144016) NatBST.empty NatBST.empty) NatBST.empty))) (NatBST.node (nat_lit 200096008) (NatBST.node (nat_lit 196116004) (NatBST.node (nat_lit 196108004) (NatBST.node (nat_lit 196104004) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 196112004) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 196124004) (NatBST.node (nat_lit 196120004) NatBST.empty NatBST.empty) NatBST.empty)) (NatBST.node (nat_lit 200128008) (NatBST.node (nat_lit 200112008) (NatBST.node (nat_lit 200104008) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 200120008) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 208064016) (NatBST.node (nat_lit 200136008) NatBST.empty NatBST.empty) NatBST.empty)))) (NatBST.node (nat_lit 224096016) (NatBST.node (nat_lit 208176016) (NatBST.node (nat_lit 208128008) (NatBST.node (nat_lit 208112008) (NatBST.node (nat_lit 208096016) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 208120008) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 208144016) (NatBST.node (nat_lit 208136008) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 208160016) NatBST.empty NatBST.empty))) (NatBST.node (nat_lit 216136008) (NatBST.node (nat_lit 216120008) (NatBST.node (nat_lit 216112008) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 216128008) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 224064032) (NatBST.node (nat_lit 224032032) NatBST.empty NatBST.empty) NatBST.empty))) (NatBST.node (nat_lit 224192032) (NatBST.node (nat_lit 224144016) (NatBST.node (nat_lit 224128008) (NatBST.node (nat_lit 224112016) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 224136008) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 224176016) (NatBST.node (nat_lit 224160016) NatBST.empty NatBST.empty) NatBST.empty)) (NatBST.node (nat_lit 240112016) (NatBST.node (nat_lit 232136008) (NatBST.node (nat_lit 232128008) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 240096016) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 240144016) (NatBST.node (nat_lit 240128016) NatBST.empty NatBST.empty) NatBST.empty))))) (NatBST.node (nat_lit 288208016) (NatBST.node (nat_lit 272128016) (NatBST.node (nat_lit 256160016) (NatBST.node (nat_lit 256096016) (NatBST.node (nat_lit 256032032) (NatBST.node (nat_lit 240176016) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 256064032) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 256128016) (NatBST.node (nat_lit 256112016) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 256144016) NatBST.empty NatBST.empty))) (NatBST.node (nat_lit 256224032) (NatBST.node (nat_lit 256192016) (NatBST.node (nat_lit 256176016) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 256208016) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 272112016) (NatBST.node (nat_lit 272096016) NatBST.empty NatBST.empty) NatBST.empty))) (NatBST.node (nat_lit 288064032) (NatBST.node (nat_lit 272192016) (NatBST.node (nat_lit 272160016) (NatBST.node (nat_lit 272144016) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 272176016) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 288032032) (NatBST.node (nat_lit 272208016) NatBST.empty NatBST.empty) NatBST.empty)) (NatBST.node (nat_lit 288160016) (NatBST.node (nat_lit 288128016) (NatBST.node (nat_lit 288096032) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 288144016) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 288192016) (NatBST.node (nat_lit 288176016) NatBST.empty NatBST.empty) NatBST.empty)))) (NatBST.node (nat_lit 320176016) (NatBST.node (nat_lit 304208016) (NatBST.node (nat_lit 304144016) (NatBST.node (nat_lit 288256032) (NatBST.node (nat_lit 288224032) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 304128016) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 304176016) (NatBST.node (nat_lit 304160016) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 304192016) NatBST.empty NatBST.empty))) (NatBST.node (nat_lit 320128016) (NatBST.node (nat_lit 320064032) (NatBST.node (nat_lit 320032032) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 320096032) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 320160016) (NatBST.node (nat_lit 320144016) NatBST.empty NatBST.empty) NatBST.empty))) (NatBST.node (nat_lit 336160016) (NatBST.node (nat_lit 320288032) (NatBST.node (nat_lit 320224032) (NatBST.node (nat_lit 320192032) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 320256032) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 336144016) (NatBST.node (nat_lit 336128016) NatBST.empty NatBST.empty) NatBST.empty)) (NatBST.node (nat_lit 352096032) (NatBST.node (nat_lit 352032032) (NatBST.node (nat_lit 336176016) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 352064032) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 352160016) (NatBST.node (nat_lit 352128032) NatBST.empty NatBST.empty) NatBST.empty)))))) (NatBST.node (nat_lit 576160032) (NatBST.node (nat_lit 448192032) (NatBST.node (nat_lit 384288032) (NatBST.node (nat_lit 384064032) (NatBST.node (nat_lit 352288032) (NatBST.node (nat_lit 352224032) (NatBST.node (nat_lit 352192032) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 352256032) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 368176016) (NatBST.node (nat_lit 368160016) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 384032032) NatBST.empty NatBST.empty))) (NatBST.node (nat_lit 384192032) (NatBST.node (nat_lit 384128032) (NatBST.node (nat_lit 384096032) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 384160032) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 384256032) (NatBST.node (nat_lit 384224032) NatBST.empty NatBST.empty) NatBST.empty))) (NatBST.node (nat_lit 416224032) (NatBST.node (nat_lit 416128032) (NatBST.node (nat_lit 416064032) (NatBST.node (nat_lit 416032032) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 416096032) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 416192032) (NatBST.node (nat_lit 416160032) NatBST.empty NatBST.empty) NatBST.empty)) (NatBST.node (nat_lit 448096032) (NatBST.node (nat_lit 448032032) (NatBST.node (nat_lit 416256032) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 448064032) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 448160032) (NatBST.node (nat_lit 448128032) NatBST.empty NatBST.empty) NatBST.empty)))) (NatBST.node (nat_lit 512160032) (NatBST.node (nat_lit 480192032) (NatBST.node (nat_lit 480064032) (NatBST.node (nat_lit 448256032) (NatBST.node (nat_lit 448224032) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 480032032) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 480128032) (NatBST.node (nat_lit 480096032) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 480160032) NatBST.empty NatBST.empty))) (NatBST.node (nat_lit 512064032) (NatBST.node (nat_lit 480256032) (NatBST.node (nat_lit 480224032) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 512032032) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 512128032) (NatBST.node (nat_lit 512096032) NatBST.empty NatBST.empty) NatBST.empty))) (NatBST.node (nat_lit 544160032) (NatBST.node (nat_lit 544064032) (NatBST.node (nat_lit 512224032) (NatBST.node (nat_lit 512192032) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 544032032) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 544128032) (NatBST.node (nat_lit 544096032) NatBST.empty NatBST.empty) NatBST.empty)) (NatBST.node (nat_lit 576064032) (NatBST.node (nat_lit 544224032) (NatBST.node (nat_lit 544192032) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 576032032) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 576128032) (NatBST.node (nat_lit 576096032) NatBST.empty NatBST.empty) NatBST.empty))))) (NatBST.node (nat_lit 736160032) (NatBST.node (nat_lit 672032032) (NatBST.node (nat_lit 608192032) (NatBST.node (nat_lit 608064032) (NatBST.node (nat_lit 576224032) (NatBST.node (nat_lit 576192032) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 608032032) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 608128032) (NatBST.node (nat_lit 608096032) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 608160032) NatBST.empty NatBST.empty))) (NatBST.node (nat_lit 640128032) (NatBST.node (nat_lit 640064032) (NatBST.node (nat_lit 640032032) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 640096032) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 640192032) (NatBST.node (nat_lit 640160032) NatBST.empty NatBST.empty) NatBST.empty))) (NatBST.node (nat_lit 704096032) (NatBST.node (nat_lit 672160032) (NatBST.node (nat_lit 672096032) (NatBST.node (nat_lit 672064032) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 672128032) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 704064032) (NatBST.node (nat_lit 704032032) NatBST.empty NatBST.empty) NatBST.empty)) (NatBST.node (nat_lit 736064032) (NatBST.node (nat_lit 704160032) (NatBST.node (nat_lit 704128032) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 736032032) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 736128032) (NatBST.node (nat_lit 736096032) NatBST.empty NatBST.empty) NatBST.empty)))) (NatBST.node (nat_lit 864096032) (NatBST.node (nat_lit 800128032) (NatBST.node (nat_lit 768128032) (NatBST.node (nat_lit 768064032) (NatBST.node (nat_lit 768032032) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 768096032) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 800064032) (NatBST.node (nat_lit 800032032) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 800096032) NatBST.empty NatBST.empty))) (NatBST.node (nat_lit 832128032) (NatBST.node (nat_lit 832064032) (NatBST.node (nat_lit 832032032) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 832096032) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 864064032) (NatBST.node (nat_lit 864032032) NatBST.empty NatBST.empty) NatBST.empty))) (NatBST.node (nat_lit 960032032) (NatBST.node (nat_lit 928032032) (NatBST.node (nat_lit 896064032) (NatBST.node (nat_lit 896032032) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 896096032) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 928096032) (NatBST.node (nat_lit 928064032) NatBST.empty NatBST.empty) NatBST.empty)) (NatBST.node (nat_lit 1024032032) (NatBST.node (nat_lit 992032032) (NatBST.node (nat_lit 960064032) NatBST.empty NatBST.empty) (NatBST.node (nat_lit 992064032) NatBST.empty NatBST.empty)) (NatBST.node (nat_lit 1088032032) (NatBST.node (nat_lit 1056032032) NatBST.empty NatBST.empty) NatBST.empty)))))))
theorem bankCells_sorted : checkCellsSorted bankRawCells (nat_lit 0) = true := by decide +kernel
theorem bankCellBST_eq : listNatEq (bankCellBST.toListAcc []) (bankRawCells.map fun r => cellKeyNat r.a r.b r.h) = true := by decide +kernel
theorem bankCover_ok : checkBankCover bankCellBST = true := by decide +kernel

end UL.Proof_clm_v4
