import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # The complete seven-vertex triangle-free graph atlas

Graph masks follow the order of NetworkX's `graph_atlas_g`, after filtering
for triangle-free graphs. The kernel checks each one-vertex extension and
each relabeling supplied below. Distinct representatives have distinct values
of an isomorphism invariant computed from their degree and neighbor-degree sums.

[NetworkX Graph Atlas](https://networkx.org/documentation/stable/reference/generated/networkx.generators.atlas.graph_atlas_g.html)
-/
namespace FiniteFlagAtlas

def levelCodes : Nat → Array Nat
  | 0 => #[0]
  | 1 => #[0]
  | 2 => #[0, 1]
  | 3 => #[0, 4, 3]
  | 4 => #[0, 32, 48, 33, 56, 13, 45]
  | 5 => #[0, 512, 5, 514, 560, 608, 517, 45, 960, 624, 101, 433, 613, 222]
  | 6 => #[0, 16384, 16392, 20, 1096, 17920, 6656, 16396, 24648, 15360, 624, 8214, 1100, 17924, 8274, 740,
      613, 31744, 2213, 8715, 8469, 1648, 17953, 24652, 435, 1118, 8286, 13074, 1520, 2661, 17957, 21158,
      28822, 17965, 9829, 16320, 22181, 22189]
  | 7 => #[0, 1048576, 36, 49152, 33793, 1097728, 1048612, 1048656, 20612, 2181, 135173, 549, 34049, 1097744, 135240, 49188,
      220, 613, 31744, 67621, 133284, 68132, 279076, 1098241, 1314976, 1048725, 1048653, 135244, 1049125, 1097764, 19718, 135528,
      1331236, 278888, 1331332, 1327249, 17957, 2064384, 135461, 135317, 278677, 1052821, 135380, 135245, 409745, 135576, 1048940, 278605,
      49701, 1314913, 1049189, 27910, 19726, 1329444, 1331364, 67804, 1332260, 135601, 278748, 69852, 1311843, 1182245, 1069157, 271523,
      1328166, 135388, 1049080, 413772, 1179868, 1311970, 1098277, 16320, 709637, 135533, 279032, 147960, 135672, 37368, 1182373, 608805,
      1065464, 1182436, 1329508, 52524, 1053176, 1771041, 1331301, 1132069, 312869, 22189, 540608, 81856, 1070757, 54949, 1330470, 1333347,
      312995, 581805, 1327469, 706085, 54957, 101598, 815324, 608030, 317093, 813421, 1779315]
  | _ => #[]

/-- Each entry packs the child index in its low seven bits and the vertex
permutation in the following three-bit digits. A triangle-forming extension
has no witness and its entry is ignored. -/
private def extensionWitnesses : Nat → Nat → Array Nat
  | 0, 0 => #[0]
  | 1, 0 => #[1024, 1025]
  | 2, 0 => #[17408, 16513, 17409, 2178]
  | 2, 1 => #[2177, 17410, 16514, 0]
  | 3, 0 => #[214016, 205057, 206849, 198786, 214017, 213122, 214018, 214020]
  | 3, 1 => #[92161, 92163, 142338, 90373, 156674, 68869, 0, 0]
  | 3, 2 => #[17794, 139652, 156677, 0, 142341, 0, 156678, 0]
  | 4, 0 => #[2311168, 2236801, 2239489, 813058, 2253825, 805890, 803202, 1607812, 2311169, 691202, 688514, 1837188, 659842, 1851524, 1852420, 2311176]
  | 4, 1 => #[1336321, 1336323, 1335427, 813062, 1061250, 2253829, 2252933, 1607817, 1118594, 2311173, 2310277, 1837193, 0, 0, 0, 0]
  | 4, 2 => #[2179458, 2179462, 1313925, 1082762, 1335429, 1061258, 1655303, 691211, 2311172, 2311177, 0, 0, 0, 0, 0, 0]
  | 4, 3 => #[813059, 1335430, 1336326, 0, 1061254, 741386, 737802, 0, 1118598, 684042, 680458, 0, 0, 0, 0, 0]
  | 4, 4 => #[231556, 214537, 217225, 1118603, 231561, 1147275, 1149963, 560397, 1852424, 0, 0, 0, 0, 0, 0, 0]
  | 4, 5 => #[659845, 1118601, 1060361, 0, 1852426, 2116747, 0, 0, 1736842, 0, 2229643, 0, 1852428, 0, 0, 0]
  | 4, 6 => #[2311175, 281739, 165259, 0, 273675, 2304013, 0, 0, 100747, 0, 2187533, 0, 0, 0, 0, 0]
  | 5, 0 => #[23282688, 22684161, 22687745, 7081219, 22709249, 7102723, 7104515, 1159556, 22823937, 7045379, 7047171, 1388932, 7032835, 1410436, 1412228, 23282697,
      23282689, 6127875, 6129667, 2765188, 6115331, 2786692, 2788484, 22823945, 5943299, 2901380, 2903172, 22709257, 2910340, 22687753, 22684169, 23282705]
  | 5, 1 => #[15483905, 15483906, 15483010, 23267462, 15468674, 23281798, 23282694, 1159564, 13742083, 22823941, 22823045, 12888202, 22808709, 12866698, 12863114, 5943314,
      13283331, 23282693, 23281797, 14723210, 23267461, 14701706, 14698122, 5484562, 0, 0, 0, 0, 0, 0, 0, 0]
  | 5, 2 => #[23094531, 13702661, 22118788, 0, 13734917, 17935368, 0, 0, 16995462, 15009931, 19418250, 0, 15017995, 19425423, 0, 0,
      18371718, 15468683, 17124490, 0, 15476747, 17131663, 0, 0, 15302926, 13738517, 15483027, 0, 13730453, 2909465, 0, 0]
  | 5, 3 => #[11297794, 10691206, 11297799, 22110733, 10723462, 0, 17935373, 0, 9273734, 7016715, 22823053, 7045396, 7032843, 0, 7029268, 0,
      11108742, 6099211, 23281805, 6127892, 6115339, 0, 6111764, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 5, 4 => #[11046020, 11046028, 1258122, 1258133, 1279626, 1279637, 8677007, 9154587, 13967881, 11108754, 0, 0, 0, 0, 0, 0,
      2311818, 2311829, 10225295, 11218971, 10232463, 11240475, 10576536, 11297823, 0, 0, 0, 0, 0, 0, 0, 0]
  | 5, 5 => #[11297797, 21631371, 11297805, 15215126, 22114315, 17462288, 12945558, 6509597, 10695690, 13374735, 13702676, 13669530, 0, 0, 0, 0,
      10228874, 0, 13276180, 0, 14767119, 0, 12727834, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 5, 6 => #[2315398, 13702669, 22118796, 0, 13734925, 17935383, 0, 0, 21725454, 18031254, 19418261, 0, 18063510, 19418268, 0, 0,
      22642958, 18490006, 17124501, 0, 18522262, 17124508, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 5, 7 => #[9219080, 2835983, 2781327, 0, 2852111, 19611800, 0, 0, 2910351, 0, 19555352, 0, 0, 0, 0, 0,
      9219095, 2778652, 2838684, 0, 2786716, 8694944, 0, 0, 2903196, 0, 8750496, 0, 0, 0, 0, 0]
  | 5, 8 => #[19612681, 13467922, 13469714, 4558105, 13455378, 4550937, 4549145, 17869983, 13283346, 4436249, 4434457, 18156703, 4412953, 18178207, 18179103, 23282723,
      19612689, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 5, 9 => #[23282698, 23282709, 18418324, 17932701, 18432660, 17896861, 12863132, 13152546, 22118802, 13676697, 0, 0, 0, 0, 0, 0,
      22562323, 0, 5802650, 0, 5788314, 0, 22121504, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 5, 10 => #[19416459, 9245077, 2450708, 0, 11104277, 21516699, 0, 0, 9147414, 11239581, 11218972, 0, 0, 0, 0, 0,
      10032662, 0, 10293404, 0, 10297885, 0, 0, 0, 19612702, 0, 13934753, 0, 0, 0, 0, 0]
  | 5, 11 => #[22630415, 22114332, 22684185, 0, 7104539, 11296930, 22644767, 0, 22225434, 11239585, 0, 0, 0, 0, 0, 0,
      22684186, 10322081, 0, 0, 0, 0, 0, 0, 19490848, 23225380, 0, 0, 0, 0, 0, 0]
  | 5, 12 => #[23282704, 22249629, 23282717, 0, 22684189, 21655586, 0, 0, 22090141, 23282722, 22249634, 0, 0, 0, 0, 0,
      21655581, 0, 22684194, 0, 22807842, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 5, 13 => #[23267480, 2830623, 2828831, 13702691, 2315424, 0, 0, 0, 2258080, 0, 0, 0, 12866724, 0, 0, 0,
      1340576, 0, 0, 0, 14701732, 0, 0, 0, 14816420, 0, 0, 0, 19605541, 0, 0, 0]
  | 6, 0 => #[224609280, 219816577, 219821057, 95161474, 219849729, 95182978, 95183874, 18535556, 220021761, 95125634, 95126530, 18764932, 95105026, 18786436, 18785540, 60655625,
      220939265, 94208130, 94209026, 20141188, 94187522, 20162692, 20161796, 61573129, 93958146, 20277380, 20276484, 61630473, 20262148, 61623305, 61620617, 195249170,
      224609281, 83198082, 83198978, 27481220, 83177474, 27502724, 27501828, 57903113, 82948098, 27617412, 27616516, 57960457, 27602180, 57953289, 57950601, 187909138,
      80654338, 28076164, 28075268, 57042953, 28060932, 57035785, 57033097, 186532882, 27888900, 56806409, 56803721, 186303506, 56760713, 186267666, 186262290, 224609317]
  | 6, 1 => #[162219009, 224609283, 224608387, 95161478, 224594051, 95182982, 95183878, 18076812, 224422019, 95125638, 95126534, 18248844, 95105030, 18263180, 18261388, 61630489,
      106344450, 220939269, 220938373, 67926666, 220924037, 67948170, 67949962, 47502355, 220752005, 68062858, 68064650, 47617043, 68071818, 47624211, 47620627, 68071846,
      110014466, 224609285, 224608389, 71596682, 224594053, 71618186, 71619978, 43832339, 224422021, 71732874, 71734666, 43947027, 71741834, 43954195, 43950611, 71741862,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6, 2 => #[124142595, 128549126, 128730119, 214712973, 128722951, 214698637, 90596367, 27954330, 128614534, 0, 181293069, 0, 181307405, 0, 27888922, 0,
      106332806, 85513355, 220938381, 123803926, 220924045, 123846934, 9342618, 57033128, 85578763, 0, 123869334, 0, 123912342, 0, 56836904, 0,
      110002822, 81843339, 224608397, 120133910, 224594061, 120176918, 5672602, 53363112, 81908747, 0, 120199318, 0, 120242326, 0, 53166888, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6, 3 => #[224602114, 218311302, 220012804, 52340746, 147896453, 61623307, 0, 0, 148183173, 61508619, 0, 0, 194790408, 61628688, 0, 0,
      220932102, 74736270, 50768266, 70616468, 127944331, 36982421, 0, 0, 128059019, 36867733, 0, 0, 60056208, 74736287, 0, 0,
      224602118, 93086350, 36088202, 92636564, 120604299, 59002517, 0, 0, 120718987, 58887829, 0, 0, 45376144, 93086367, 0, 0,
      95182990, 95183003, 94209044, 52340775, 61623317, 52319273, 0, 0, 61508629, 52089897, 0, 0, 95183007, 61628727, 0, 0]
  | 6, 4 => #[162097156, 185650313, 162097164, 94932115, 162089996, 94924947, 27888923, 85513383, 27888906, 0, 128585877, 0, 128614549, 0, 85578795, 0,
      26053898, 0, 127209621, 0, 127238293, 0, 84661291, 0, 10736784, 0, 160445857, 0, 160474529, 0, 69457081, 0,
      7703818, 0, 112529557, 0, 112558229, 0, 73651243, 0, 18076816, 0, 145765793, 0, 145794465, 0, 84137145, 0,
      18535568, 0, 143013281, 0, 143041953, 0, 85513401, 0, 185126174, 0, 185126195, 0, 185104691, 0, 85578825, 0]
  | 6, 5 => #[128730117, 143185291, 128730125, 159469207, 128722957, 159476375, 95183901, 72930861, 139711499, 139711505, 137710743, 61620643, 137717911, 61606307, 80532525, 16090428,
      206933002, 147510288, 144577686, 95159712, 144613526, 95166880, 84661290, 181502776, 0, 0, 0, 0, 0, 0, 0, 0,
      210275978, 0, 82118422, 0, 82125590, 0, 73455018, 0, 140039440, 0, 178131104, 0, 178159776, 0, 178159800, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6, 6 => #[146105350, 212624399, 161027341, 49645596, 161063181, 49631260, 182568984, 70618286, 144233614, 212165661, 218658071, 61623340, 218672407, 61630508, 173967394, 36343611,
      142857358, 212624413, 218199319, 61164588, 218213655, 61171756, 175343650, 34967355, 0, 0, 0, 0, 0, 0, 0, 0,
      203597196, 37063962, 0, 0, 0, 0, 0, 0, 73651221, 42259882, 0, 0, 0, 0, 0, 0,
      73192469, 44094890, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6, 7 => #[95183879, 123846927, 124135439, 95159708, 124142607, 95166876, 0, 0, 123912335, 0, 94997532, 0, 94990364, 0, 0, 0,
      106344463, 85513372, 85853852, 23252143, 85861020, 23230639, 0, 0, 85578780, 0, 23283503, 0, 23276335, 0, 0, 0,
      110014479, 81843356, 82183836, 19582127, 82191004, 19560623, 0, 0, 81908764, 0, 19613487, 0, 19606319, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6, 8 => #[224551048, 69457040, 162202904, 207752866, 162210072, 207774370, 28017969, 69457089, 84006288, 0, 218959138, 0, 218980642, 0, 84006337, 0,
      84465040, 0, 220794146, 0, 220815650, 0, 84465089, 0, 141216798, 0, 19582132, 0, 19560628, 0, 73651276, 0,
      73651216, 155766046, 224529570, 23186740, 224551074, 23165236, 73651265, 84465100, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6, 9 => #[207456265, 107389203, 107390995, 9351583, 107369491, 9344415, 9342623, 91456563, 107140115, 9229727, 9227935, 91513907, 9206431, 91499571, 91496883, 187909191,
      208431129, 175399209, 175401001, 42381753, 175393833, 42374585, 42372793, 149832778, 175279145, 42259897, 42258105, 149603402, 42236601, 149567562, 149562186, 158549082,
      158549010, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      42381734, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6, 10 => #[147510282, 135386517, 169070742, 211881635, 169056406, 211903139, 37063074, 169510709, 219259283, 140170271, 0, 0, 0, 0, 0, 0,
      202486164, 0, 102078624, 0, 102092960, 0, 193103284, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      222858522, 102945965, 211881644, 186262336, 211903148, 186255168, 126396991, 35444047, 156844840, 74809784, 0, 0, 0, 0, 0, 0,
      134927786, 0, 155959610, 0, 155916602, 0, 156443467, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6, 11 => #[220932107, 47502359, 222579862, 147215522, 218311317, 0, 0, 0, 222390805, 135384739, 0, 0, 88892193, 0, 0, 0,
      220932124, 162022832, 162210095, 50580157, 145632300, 0, 0, 0, 136957228, 94179518, 0, 0, 55862074, 0, 0, 0,
      118823063, 187901988, 138597794, 80123062, 156642339, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      149554992, 88892227, 54946365, 54946382, 187712958, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6, 12 => #[128550924, 147903641, 162095387, 85513385, 162073883, 85506217, 0, 0, 85578778, 0, 61607213, 0, 61628717, 0, 0, 0,
      84661274, 0, 61148461, 0, 61169965, 0, 0, 0, 6542638, 0, 27952575, 0, 27931071, 0, 0, 0,
      73651226, 0, 53808429, 0, 53829933, 0, 0, 0, 17552686, 0, 24282559, 0, 24261055, 0, 0, 0,
      18470190, 0, 22447551, 0, 22426047, 0, 0, 0, 143185346, 0, 143185360, 0, 143178192, 0, 0, 0]
  | 6, 13 => #[95183885, 143185308, 128722973, 48611632, 128730141, 48568624, 0, 0, 139711516, 139711538, 52085424, 16068933, 52042416, 16090437, 0, 0,
      138663194, 147969070, 117988012, 88641341, 118016684, 88634173, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      134927770, 0, 107305004, 0, 107333676, 0, 0, 0, 144233646, 0, 74353725, 0, 74346557, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6, 14 => #[60978190, 220736795, 136197405, 137602349, 146974493, 0, 91499568, 0, 224551963, 60978219, 0, 0, 159528365, 0, 0, 0,
      149554973, 0, 88919088, 0, 220751153, 0, 57043012, 0, 160044461, 0, 0, 0, 60978241, 0, 0, 0,
      157163805, 141795629, 195242033, 53521729, 83113008, 0, 52973380, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      80532528, 0, 51425092, 0, 44463172, 0, 220932181, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6, 15 => #[223087888, 103557922, 135517344, 135517366, 207774369, 103565109, 0, 0, 135646368, 135646390, 159721908, 216670792, 0, 0, 0, 0,
      206835359, 0, 0, 0, 162087347, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      223612078, 223087940, 118343741, 135701969, 52235071, 26518995, 0, 0, 118150205, 135379409, 88354637, 193751132, 0, 0, 0, 0,
      88870715, 0, 0, 0, 94462667, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6, 16 => #[224609297, 10865827, 11896227, 0, 11284259, 136226101, 0, 0, 10582691, 135122229, 137701813, 0, 0, 0, 0, 0,
      9222563, 0, 137259189, 0, 136924981, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      224609330, 141453381, 140419397, 0, 141887941, 136226130, 0, 0, 141053765, 135122258, 137701842, 0, 0, 0, 0, 0,
      138792261, 0, 137259218, 0, 136925010, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6, 17 => #[224609298, 11898022, 11896230, 7688631, 11874726, 7702967, 7703863, 11898057, 11645350, 7645623, 7646519, 11840713, 7632183, 11826377, 11822793, 187909210,
      9351590, 6728119, 6729015, 10923209, 6714679, 10908873, 10905289, 186532954, 6542647, 10736841, 10733257, 186303578, 10697417, 186267738, 186262362, 37064037,
      195249189, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6, 18 => #[162219027, 210077096, 224405926, 0, 220021799, 117528376, 0, 0, 220021801, 118399292, 162030903, 0, 0, 0, 0, 0,
      178676776, 27608507, 0, 0, 120673336, 122572875, 0, 0, 220938428, 137578191, 0, 0, 0, 0, 0, 0,
      186016808, 20268475, 0, 0, 128013368, 107892811, 0, 0, 224608444, 159598287, 0, 0, 0, 0, 0, 0,
      18695995, 110014544, 0, 0, 105272011, 181809243, 0, 0, 162219087, 185493598, 0, 0, 0, 0, 0, 0]
  | 6, 19 => #[26914964, 162160807, 27947178, 0, 27954346, 0, 27954369, 0, 146920743, 0, 218443064, 0, 218457400, 0, 162144716, 0,
      14800170, 207258296, 27616574, 0, 27602238, 0, 93882067, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      18470186, 214598328, 20276542, 0, 20262206, 0, 82872019, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      18470209, 138663244, 84790355, 0, 84768851, 0, 26453600, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6, 20 => #[21778198, 91513007, 91513896, 0, 204228010, 184757053, 0, 0, 222463402, 169962301, 0, 0, 24405306, 158469325, 0, 0,
      91513900, 108306757, 155346747, 0, 0, 0, 0, 0, 159721918, 171206866, 0, 0, 0, 0, 0, 0,
      95126572, 126714181, 137054011, 0, 137472446, 193169618, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      18729155, 118825816, 94209102, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6, 21 => #[17946005, 147510315, 177804076, 218246848, 177832748, 218261184, 22122308, 194675795, 160522921, 135976121, 0, 0, 0, 0, 0, 0,
      101373482, 0, 219223485, 0, 219259325, 0, 160637652, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      14865581, 0, 137508291, 0, 137536963, 0, 185713111, 0, 194020796, 0, 0, 0, 0, 0, 0, 0,
      134927809, 0, 93064913, 0, 93086417, 0, 194020831, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6, 22 => #[95183895, 218830125, 211591344, 0, 173250608, 224421187, 95183942, 0, 207790509, 16090432, 220867651, 0, 0, 0, 0, 0,
      13413164, 176265663, 176437701, 0, 143333188, 47620689, 86926422, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      6182444, 0, 139895236, 0, 169068101, 0, 90189654, 0, 169070783, 0, 43784017, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6, 23 => #[28017944, 35902766, 162210097, 69449924, 162202929, 69457092, 0, 0, 50517422, 0, 83999172, 0, 84006340, 0, 0, 0,
      51434926, 0, 84457924, 0, 84465092, 0, 0, 0, 73651266, 0, 73651284, 0, 73644116, 0, 0, 0,
      44291118, 84465090, 73644100, 84465108, 73651268, 84457940, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6, 24 => #[216115230, 128034868, 128013363, 0, 128034867, 0, 126988359, 0, 127969460, 48419912, 0, 0, 0, 0, 0, 0,
      126134452, 47502408, 0, 0, 0, 0, 0, 0, 150290632, 195191897, 0, 0, 0, 0, 0, 0,
      223448130, 193498452, 194080848, 0, 194088016, 0, 60469339, 0, 193629268, 27101405, 0, 0, 0, 0, 0, 0,
      194088020, 28018909, 0, 0, 0, 0, 0, 0, 27888093, 28018916, 0, 0, 0, 0, 0, 0]
  | 6, 25 => #[61628703, 223633591, 28075321, 162210121, 50745016, 0, 0, 0, 50515640, 0, 0, 0, 61628748, 0, 0, 0,
      194273467, 0, 102150351, 0, 204229838, 0, 0, 0, 204115150, 0, 0, 0, 59002588, 0, 0, 0,
      179593403, 0, 109490383, 0, 222579918, 0, 0, 0, 222465230, 0, 0, 0, 36982492, 0, 0, 0,
      118825813, 0, 127217760, 0, 17714911, 0, 0, 0, 17485535, 0, 0, 0, 159721958, 0, 0, 0]
  | 6, 26 => #[17660192, 138596024, 179376570, 61476427, 223633594, 0, 0, 0, 135100728, 0, 0, 0, 57958731, 0, 0, 0,
      135910717, 0, 203175250, 0, 204229841, 0, 0, 0, 171012430, 0, 0, 0, 161292636, 0, 0, 0,
      146979005, 193105102, 222390865, 150079196, 126174802, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      17660246, 0, 111788641, 0, 158541921, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6, 27 => #[42235681, 156440767, 156264255, 126169431, 219759289, 0, 95169615, 0, 219821113, 94994895, 0, 0, 71595850, 0, 0, 0,
      67925818, 181158737, 181049425, 91491555, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      71595834, 173818705, 173709393, 95161571, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      52041549, 155736541, 155848541, 147921639, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6, 28 => #[15305506, 222858561, 18204093, 101624401, 18168253, 101602897, 59805396, 193693789, 218343615, 128615507, 0, 0, 0, 0, 0, 0,
      222858555, 0, 0, 0, 0, 0, 0, 0, 94577360, 0, 0, 0, 0, 0, 0, 0,
      193498436, 0, 135689430, 0, 135703766, 0, 156844898, 0, 82428503, 0, 0, 0, 0, 0, 0, 0,
      149988693, 0, 0, 0, 0, 0, 0, 0, 82347871, 0, 0, 0, 0, 0, 0, 0]
  | 6, 29 => #[70616483, 216017598, 140419388, 0, 214214846, 35565906, 0, 0, 141887936, 160064211, 203203919, 0, 0, 0, 0, 0,
      141453376, 0, 203638479, 0, 160539091, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      52339013, 216017622, 0, 0, 214214870, 74809826, 0, 0, 156483800, 45395041, 0, 0, 0, 0, 0, 0,
      156902232, 0, 0, 0, 44437217, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6, 30 => #[224609316, 56654147, 50580163, 0, 36002243, 211591383, 0, 0, 53136451, 224609368, 216335703, 0, 0, 0, 0, 0,
      60129731, 204237015, 211591384, 0, 220735959, 224609379, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      44830531, 0, 224609367, 0, 216335704, 0, 0, 0, 222383703, 0, 211591395, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6, 31 => #[219259315, 211387088, 207129291, 117549919, 218318537, 0, 0, 0, 207258315, 117614431, 101493596, 54758247, 0, 0, 0, 0,
      178348874, 220807646, 0, 0, 111772506, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      211387083, 109356895, 118008668, 46500711, 0, 0, 0, 0, 118137692, 46307175, 156436324, 155870057, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6, 32 => #[224463284, 218648276, 180900683, 203511263, 218648268, 0, 0, 0, 185208653, 176972642, 0, 0, 18459484, 0, 0, 0,
      185667405, 178348898, 0, 0, 17541980, 0, 0, 0, 123864925, 123864936, 0, 0, 182585188, 0, 0, 0,
      185093963, 224477663, 122696539, 187706726, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6, 33 => #[16090422, 24277198, 24277201, 0, 27888977, 161089247, 0, 0, 27888974, 0, 150282591, 0, 0, 0, 0, 0,
      14793041, 138574559, 195120225, 0, 124142691, 126490215, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      18535633, 0, 186262371, 0, 181508193, 0, 0, 0, 135122271, 0, 108306791, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6, 34 => #[17681717, 28076239, 218784467, 0, 218959187, 194217056, 0, 0, 27872847, 138792286, 193999328, 0, 0, 0, 0, 0,
      6671698, 0, 93105249, 0, 92829281, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      17681746, 0, 74755169, 0, 74479201, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      42252770, 0, 185843944, 0, 155875432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6, 35 => #[224609351, 224608475, 224609371, 85857510, 224602203, 85893350, 85894246, 52340841, 224487515, 85836006, 85836902, 52283497, 85801062, 52254825, 52249449, 214272234,
      224609370, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      220939354, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      205884773, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6, 36 => #[112500936, 224609373, 207836252, 0, 218671580, 181307495, 0, 0, 220735965, 224609384, 173560679, 0, 0, 0, 0, 0,
      220735964, 182855783, 0, 0, 224421222, 178675945, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      224609372, 0, 220867686, 0, 0, 0, 0, 0, 219759335, 0, 185667433, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6, 37 => #[224609369, 224609380, 220881124, 0, 224593252, 222986729, 0, 0, 220752100, 0, 208424041, 0, 0, 0, 0, 0,
      222528868, 224535017, 0, 0, 224551145, 187851882, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      204237028, 0, 220810345, 0, 0, 0, 0, 0, 220939369, 0, 195248362, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | _, _ => #[]
end FiniteFlagAtlas

namespace FiniteFlagAtlas
open Finset SimpleGraph

/-- Bit index for an unordered pair. This is the triangular graph6 edge order,
with the earliest edge in the least significant bit. -/
def edgeBit (c i j : Nat) : Bool :=
  decide (i ≠ j) && c.testBit (max i j * (max i j - 1) / 2 + min i j)

def code (j : Fin 107) : Nat := (levelCodes 7)[j.val]?.getD 0

def graphOfCode (n c : Nat) : SimpleGraph (Fin n) where
  Adj i j := edgeBit c i.val j.val = true
  symm := ⟨fun i j h => by
    simpa only [edgeBit, max_comm j.val i.val, min_comm j.val i.val, ne_comm] using h⟩
  loopless := ⟨fun i => by simp [edgeBit]⟩

def representative (j : Fin 107) : SimpleGraph (Fin 7) := graphOfCode 7 (code j)

@[simp] theorem representative_adj (j : Fin 107) (a b : Fin 7) :
    (representative j).Adj a b ↔ edgeBit (code j) a b = true := Iff.rfl

private def extendBit (n c u i j : Nat) : Bool :=
  if i = n then decide (j ≠ n) && u.testBit j
  else if j = n then u.testBit i else edgeBit c i j

private def independent (n c u : Nat) : Prop :=
  ∀ i j : Fin n, u.testBit i → u.testBit j → edgeBit c i j = false

private instance (n c u : Nat) : Decidable (independent n c u) :=
  inferInstanceAs (Decidable (∀ i j : Fin n, u.testBit i → u.testBit j → edgeBit c i j = false))

private def digit (n w : Nat) (i : Fin (n+1)) : Fin (n+1) :=
  ⟨(((w / 128) >>> (3*i.val)) % 8) % (n+1), Nat.mod_lt _ (by omega)⟩

private def validWitness (n c u w : Nat) : Prop :=
  w % 128 < (levelCodes (n+1)).size ∧
  (∀ i j : Fin (n+1), digit n w i = digit n w j → i = j) ∧
   ∀ i j : Fin (n+1), extendBit n c u i j =
     edgeBit ((levelCodes (n+1))[w%128]?.getD 0) (digit n w i) (digit n w j)

private instance (n c u w : Nat) : Decidable (validWitness n c u w) := by
  unfold validWitness
  infer_instance

private def rowOK (n i : Nat) : Prop := ∀ u : Fin (2^n),
  let c := (levelCodes n)[i]?.getD 0
  independent n c u → validWitness n c u ((extensionWitnesses n i)[u.val]?.getD 0)

private instance (n i : Nat) : Decidable (rowOK n i) := by
  unfold rowOK
  infer_instance

-- Keep independent kernel reductions sequential to bound memory on CI runners.
set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 12000000

private theorem c0_0 : rowOK 0 0 := by decide +kernel
private theorem checked0 (j : Fin (levelCodes 0).size) : rowOK 0 j := by
  change Fin 1 at j
  fin_cases j
  · exact c0_0
private theorem c1_0 : rowOK 1 0 := by decide +kernel
private theorem checked1 (j : Fin (levelCodes 1).size) : rowOK 1 j := by
  change Fin 1 at j
  fin_cases j
  · exact c1_0
private theorem c2_0 : rowOK 2 0 := by decide +kernel
private theorem c2_1 : rowOK 2 1 := by decide +kernel
private theorem checked2 (j : Fin (levelCodes 2).size) : rowOK 2 j := by
  change Fin 2 at j
  fin_cases j
  · exact c2_0
  · exact c2_1
private theorem c3_0 : rowOK 3 0 := by decide +kernel
private theorem c3_1 : rowOK 3 1 := by decide +kernel
private theorem c3_2 : rowOK 3 2 := by decide +kernel
private theorem checked3 (j : Fin (levelCodes 3).size) : rowOK 3 j := by
  change Fin 3 at j
  fin_cases j
  · exact c3_0
  · exact c3_1
  · exact c3_2
private theorem c4_0 : rowOK 4 0 := by decide +kernel
private theorem c4_1 : rowOK 4 1 := by decide +kernel
private theorem c4_2 : rowOK 4 2 := by decide +kernel
private theorem c4_3 : rowOK 4 3 := by decide +kernel
private theorem c4_4 : rowOK 4 4 := by decide +kernel
private theorem c4_5 : rowOK 4 5 := by decide +kernel
private theorem c4_6 : rowOK 4 6 := by decide +kernel
private theorem checked4 (j : Fin (levelCodes 4).size) : rowOK 4 j := by
  change Fin 7 at j
  fin_cases j
  · exact c4_0
  · exact c4_1
  · exact c4_2
  · exact c4_3
  · exact c4_4
  · exact c4_5
  · exact c4_6
private theorem c5_0 : rowOK 5 0 := by decide +kernel
private theorem c5_1 : rowOK 5 1 := by decide +kernel
private theorem c5_2 : rowOK 5 2 := by decide +kernel
private theorem c5_3 : rowOK 5 3 := by decide +kernel
private theorem c5_4 : rowOK 5 4 := by decide +kernel
private theorem c5_5 : rowOK 5 5 := by decide +kernel
private theorem c5_6 : rowOK 5 6 := by decide +kernel
private theorem c5_7 : rowOK 5 7 := by decide +kernel
private theorem c5_8 : rowOK 5 8 := by decide +kernel
private theorem c5_9 : rowOK 5 9 := by decide +kernel
private theorem c5_10 : rowOK 5 10 := by decide +kernel
private theorem c5_11 : rowOK 5 11 := by decide +kernel
private theorem c5_12 : rowOK 5 12 := by decide +kernel
private theorem c5_13 : rowOK 5 13 := by decide +kernel
private theorem checked5 (j : Fin (levelCodes 5).size) : rowOK 5 j := by
  change Fin 14 at j
  fin_cases j
  · exact c5_0
  · exact c5_1
  · exact c5_2
  · exact c5_3
  · exact c5_4
  · exact c5_5
  · exact c5_6
  · exact c5_7
  · exact c5_8
  · exact c5_9
  · exact c5_10
  · exact c5_11
  · exact c5_12
  · exact c5_13
private theorem c6_0 : rowOK 6 0 := by decide +kernel
private theorem c6_1 : rowOK 6 1 := by decide +kernel
private theorem c6_2 : rowOK 6 2 := by decide +kernel
private theorem c6_3 : rowOK 6 3 := by decide +kernel
private theorem c6_4 : rowOK 6 4 := by decide +kernel
private theorem c6_5 : rowOK 6 5 := by decide +kernel
private theorem c6_6 : rowOK 6 6 := by decide +kernel
private theorem c6_7 : rowOK 6 7 := by decide +kernel
private theorem c6_8 : rowOK 6 8 := by decide +kernel
private theorem c6_9 : rowOK 6 9 := by decide +kernel
private theorem c6_10 : rowOK 6 10 := by decide +kernel
private theorem c6_11 : rowOK 6 11 := by decide +kernel
private theorem c6_12 : rowOK 6 12 := by decide +kernel
private theorem c6_13 : rowOK 6 13 := by decide +kernel
private theorem c6_14 : rowOK 6 14 := by decide +kernel
private theorem c6_15 : rowOK 6 15 := by decide +kernel
private theorem c6_16 : rowOK 6 16 := by decide +kernel
private theorem c6_17 : rowOK 6 17 := by decide +kernel
private theorem c6_18 : rowOK 6 18 := by decide +kernel
private theorem c6_19 : rowOK 6 19 := by decide +kernel
private theorem c6_20 : rowOK 6 20 := by decide +kernel
private theorem c6_21 : rowOK 6 21 := by decide +kernel
private theorem c6_22 : rowOK 6 22 := by decide +kernel
private theorem c6_23 : rowOK 6 23 := by decide +kernel
private theorem c6_24 : rowOK 6 24 := by decide +kernel
private theorem c6_25 : rowOK 6 25 := by decide +kernel
private theorem c6_26 : rowOK 6 26 := by decide +kernel
private theorem c6_27 : rowOK 6 27 := by decide +kernel
private theorem c6_28 : rowOK 6 28 := by decide +kernel
private theorem c6_29 : rowOK 6 29 := by decide +kernel
private theorem c6_30 : rowOK 6 30 := by decide +kernel
private theorem c6_31 : rowOK 6 31 := by decide +kernel
private theorem c6_32 : rowOK 6 32 := by decide +kernel
private theorem c6_33 : rowOK 6 33 := by decide +kernel
private theorem c6_34 : rowOK 6 34 := by decide +kernel
private theorem c6_35 : rowOK 6 35 := by decide +kernel
private theorem c6_36 : rowOK 6 36 := by decide +kernel
private theorem c6_37 : rowOK 6 37 := by decide +kernel
private theorem checked6 (j : Fin (levelCodes 6).size) : rowOK 6 j := by
  change Fin 38 at j
  fin_cases j
  · exact c6_0
  · exact c6_1
  · exact c6_2
  · exact c6_3
  · exact c6_4
  · exact c6_5
  · exact c6_6
  · exact c6_7
  · exact c6_8
  · exact c6_9
  · exact c6_10
  · exact c6_11
  · exact c6_12
  · exact c6_13
  · exact c6_14
  · exact c6_15
  · exact c6_16
  · exact c6_17
  · exact c6_18
  · exact c6_19
  · exact c6_20
  · exact c6_21
  · exact c6_22
  · exact c6_23
  · exact c6_24
  · exact c6_25
  · exact c6_26
  · exact c6_27
  · exact c6_28
  · exact c6_29
  · exact c6_30
  · exact c6_31
  · exact c6_32
  · exact c6_33
  · exact c6_34
  · exact c6_35
  · exact c6_36
  · exact c6_37
private theorem checked (n : Nat) (hn : n < 7) :
    ∀ j : Fin (levelCodes n).size, rowOK n j := by
  interval_cases n
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6

private def NoTriangle {Y : Type*} (G : SimpleGraph Y) : Prop :=
  ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → False

private def Classifies (n : Nat) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ k : Fin (levelCodes n).size, ∃ e : Fin n ≃ Fin n, ∀ i j,
    G.Adj (e i) (e j) ↔ edgeBit ((levelCodes n)[k.val]?.getD 0) i j = true

private def keepLast {n : Nat} (e : Fin n ≃ Fin n) : Fin (n+1) ≃ Fin (n+1) where
  toFun := Fin.lastCases (Fin.last n) (fun i => (e i).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun i => (e.symm i).castSucc)
  left_inv i := by refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  right_inv i := by refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

@[simp] private theorem keepLast_last {n : Nat} (e : Fin n ≃ Fin n) :
    keepLast e (Fin.last n) = Fin.last n := by simp [keepLast]

@[simp] private theorem keepLast_cast {n : Nat} (e : Fin n ≃ Fin n) (i : Fin n) :
    keepLast e i.castSucc = (e i).castSucc := by simp [keepLast]

private theorem bitmask_exists {n : Nat} (p : Fin n → Bool) :
    ∃ u : Fin (2^n), ∀ i : Fin n, u.val.testBit i = p i := by
  let b := BitVec.ofBoolListLE (List.ofFn p)
  refine ⟨⟨b.toNat, by simpa [b] using b.isLt⟩, ?_⟩
  intro i
  change b.getLsbD i = p i
  rw [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]
  simp [i.isLt]

private theorem classify_step (n : Nat) (G : SimpleGraph (Fin (n+1))) (ht : NoTriangle G)
    (previous : Classifies n (G.comap Fin.castSucc))
    (checks : ∀ k : Fin (levelCodes n).size, rowOK n k) : Classifies (n+1) G := by
  classical
  obtain ⟨k, e, he⟩ := previous
  let old := (levelCodes n)[k.val]?.getD 0
  let last := Fin.last n
  obtain ⟨u, hu⟩ := bitmask_exists (fun i => decide (G.Adj last (e i).castSucc))
  have ind : independent n old u := by
    intro i j ai aj
    have ix : G.Adj last (e i).castSucc := of_decide_eq_true ((hu i).symm.trans ai)
    have jx : G.Adj last (e j).castSucc := of_decide_eq_true ((hu j).symm.trans aj)
    apply Bool.eq_false_iff.mpr
    intro ij
    exact ht last (e i).castSucc (e j).castSucc ix jx ((he i j).mpr ij)
  let w := (extensionWitnesses n k)[u.val]?.getD 0
  have yes : validWitness n old u w := checks k u ind
  obtain ⟨hindex, hinj, hmatch⟩ := yes
  let perm := Equiv.ofBijective (digit n w)
    ((Finite.injective_iff_bijective).mp (fun i j eq => hinj i j eq))
  have actual (i j : Fin (n+1)) :
      G.Adj (keepLast e i) (keepLast e j) ↔ extendBit n old u i j = true := by
    refine Fin.lastCases ?_ (fun a => ?_) i
    · refine Fin.lastCases ?_ (fun b => ?_) j
      · simp [extendBit]
      · simp [extendBit, ne_of_lt b.isLt, hu, last]
    · refine Fin.lastCases ?_ (fun b => ?_) j
      · simpa [extendBit, ne_of_lt a.isLt, hu, last] using
          (G.adj_comm (u := (e a).castSucc) (v := Fin.last n))
      · simpa [extendBit, ne_of_lt a.isLt, ne_of_lt b.isLt, old] using he a b
  refine ⟨⟨w%128, hindex⟩, perm.symm.trans (keepLast e), ?_⟩
  intro i j
  change G.Adj (keepLast e (perm.symm i)) (keepLast e (perm.symm j)) ↔ _
  rw [actual, hmatch]
  change edgeBit _ (perm (perm.symm i)) (perm (perm.symm j)) = true ↔ _
  simp

private theorem classify_up_to (checks : ∀ n, n < 7 → ∀ k : Fin (levelCodes n).size, rowOK n k)
    (n : Nat) (hn : n ≤ 7) (G : SimpleGraph (Fin n)) (ht : NoTriangle G) : Classifies n G := by
  induction n with
  | zero => exact ⟨⟨0, by decide⟩, Equiv.refl _, fun i => Fin.elim0 i⟩
  | succ n ih =>
    apply classify_step n G ht _ (checks n (by omega))
    exact ih (by omega) (G.comap Fin.castSucc) fun x y z xy xz yz =>
      ht x.castSucc y.castSucc z.castSucc xy xz yz


private theorem triangleFree_of_cliqueFree {X : Type*} (G : SimpleGraph X) (hG : G.CliqueFree 3) :
    NoTriangle G := by
  classical
  intro x y z xy xz yz
  exact hG {x, y, z} (is3Clique_triple_iff.mpr ⟨xy, xz, yz⟩)

private theorem all_samples (checks : ∀ n, n < 7 → ∀ k : Fin (levelCodes n).size, rowOK n k)
    {X : Type*} (G : SimpleGraph X) (hG : G.CliqueFree 3) (l : Fin 7 ≃ X) :
    ∃ j : Fin 107, Nonempty (representative j ≃g G) := by
  have ht : NoTriangle (G.comap l) := fun i j k =>
    triangleFree_of_cliqueFree G hG (l i) (l j) (l k)
  obtain ⟨j, e, he⟩ := classify_up_to checks 7 (by decide) (G.comap l) ht
  refine ⟨j, ⟨{ toEquiv := e.trans l, map_rel_iff' := ?_ }⟩⟩
  exact he _ _

private theorem cover_induced (checks : ∀ n, n < 7 → ∀ k : Fin (levelCodes n).size, rowOK n k)
    {X : Type*} (G : SimpleGraph X) (hG : G.CliqueFree 3) (S : Finset X) (hS : S.card = 7) :
    ∃ j : Fin 107, Nonempty (representative j ≃g G.induce (S : Set X)) := by
  classical
  let l : Fin 7 ≃ ↥S := (Fintype.equivFinOfCardEq (by simpa using hS : Fintype.card ↥S = 7)).symm
  have hsG : (G.induce (S : Set X)).CliqueFree 3 := by
    apply ((G.cliqueFree_induce_iff (S : Set X) 3).mpr)
    intro t _ ht
    exact hG t ht
  exact all_samples checks _ hsG l

/-- Degree and neighbor-degree sums give an isomorphism invariant that happens
to separate every graph in this finite catalogue. -/
private def neighborSum (c : Nat) (w : Fin 7 → Nat) (x : Fin 7) : Nat :=
  ∑ y : Fin 7, if edgeBit c x y then w y else 0

private def degreeWeight (c : Nat) (x : Fin 7) := 23 + neighborSum c (fun _ => 1) x
private def score (c : Nat) (x : Fin 7) := 23 * degreeWeight c x + neighborSum c (degreeWeight c) x
private def signature (c : Nat) : Nat := ∑ x : Fin 7, (score c x)^3

private theorem signature_invariant {i j : Fin 107} (e : representative i ≃g representative j) :
    signature (code i) = signature (code j) := by
  have adj (x y : Fin 7) : edgeBit (code i) x y = edgeBit (code j) (e x) (e y) :=
    Bool.eq_iff_iff.mpr (e.map_rel_iff.symm : (representative i).Adj x y ↔ _)
  have transfer (w v : Fin 7 → Nat) (h : ∀ x, w x = v (e x)) (x : Fin 7) :
      neighborSum (code i) w x = neighborSum (code j) v (e x) := by
    unfold neighborSum
    calc
      _ = ∑ y : Fin 7, if edgeBit (code j) (e x) (e y) then v (e y) else 0 := by
        apply sum_congr rfl
        intro y _
        rw [adj, h]
      _ = _ := e.toEquiv.sum_comp (fun y => if edgeBit (code j) (e x) y then v y else 0)
  have deg (x : Fin 7) : degreeWeight (code i) x = degreeWeight (code j) (e x) :=
    congrArg (23 + ·) (transfer (fun _ => 1) (fun _ => 1) (fun _ => rfl) x)
  have hs (x : Fin 7) : score (code i) x = score (code j) (e x) := by
    unfold score
    rw [deg, transfer _ _ deg]
  unfold signature
  simp_rw [hs]
  exact e.toEquiv.sum_comp (fun x => score (code j) x ^ 3)

private def signatures : Array Nat := #[
  1036251223, 1122385397, 1218147989, 1208519571, 1324172323, 1314248981, 1304282163, 1294653745,
  1420670167, 1441091747, 1420625251, 1410353717, 1410306497, 1400383155, 1400044755, 1390416337,
  1527406155, 1516774903, 1569539633, 1537910147, 1527366993, 1516733737, 1517082205, 1506458453,
  1506804341, 1527225921, 1506759425, 1506069089, 1496487891, 1496145747, 1645189861, 1645064317,
  1634508179, 1634149655, 1623867141, 1623510891, 1612879639, 1710149377, 1666737041, 1645030897,
  1634732855, 1634022389, 1623827979, 1623117513, 1613190691, 1612838473, 1613540329, 1613543191,
  1602563189, 1602566933, 1602909077, 1763229101, 1752666279, 1741290841, 1741657441, 1774278025,
  1752545913, 1751815341, 1741617997, 1741891339, 1741169053, 1730973203, 1730612915, 1730610641,
  1730250635, 1730616953, 1731324035, 1719615627, 1719975627, 1719971877, 1708984375, 1893079367,
  1871207155, 1892837447, 1881279645, 1871085655, 1871091955, 1860150785, 1860069293, 1859326319,
  1860060443, 1848771303, 1848767259, 1848400659, 1849135347, 1849054143, 1837762177, 1837395577,
  1837391821, 2001530545, 2023090193, 2001324991, 1990015049, 1978699761, 1989169055, 1978617411,
  1977862017, 1966933447, 1967308135, 1966937497, 2120735357, 2165711173, 2120651861, 2108950587,
  2097248737, 2251778069, 2395421731]


private theorem signature_values : ∀ i : Fin 107,
    signature (code i) = signatures[i.val]?.getD 0 := by decide +kernel

private theorem signatures_separate : ∀ i j : Fin 107,
    signatures[i.val]?.getD 0 = signatures[j.val]?.getD 0 → i = j := by decide +kernel

/-- Distinct catalogue rows are nonisomorphic. -/
theorem representative_index_eq {i j : Fin 107} (e : representative i ≃g representative j) : i = j := by
  apply signatures_separate
  rw [← signature_values, ← signature_values]
  exact signature_invariant e

private theorem triangle_check : ∀ j : Fin 107, ∀ a b c : Fin 7,
    edgeBit (code j) a b → edgeBit (code j) a c → edgeBit (code j) b c = false := by
  decide +kernel

theorem representative_cliqueFree (j : Fin 107) : (representative j).CliqueFree 3 := by
  intro s hs
  obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp hs
  exact Bool.noConfusion ((triangle_check j a b c ab ac).symm.trans bc)

#print axioms representative_index_eq
#print axioms representative_cliqueFree

/-- On every seven-element vertex type, each triangle-free graph is isomorphic
to one of the 107 representatives in the flag certificate. -/
theorem classify_seven {X : Type*} [Fintype X] (G : SimpleGraph X) (hG : G.CliqueFree 3)
    (hc : Fintype.card X = 7) : ∃ j : Fin 107, Nonempty (representative j ≃g G) :=
  all_samples checked G hG (Fintype.equivFinOfCardEq hc).symm

/-- Every induced seven-vertex sample of a triangle-free graph has a unique
catalogue index. This matches the ordering of the numerical coefficient rows. -/
theorem unique_induced_class {X : Type*} (G : SimpleGraph X) (hG : G.CliqueFree 3)
    (S : Finset X) (hS : S.card = 7) :
    ∃! j : Fin 107, Nonempty (representative j ≃g G.induce (S : Set X)) := by
  obtain ⟨j, ⟨e⟩⟩ := cover_induced checked G hG S hS
  refine ⟨j, ⟨e⟩, ?_⟩
  rintro k ⟨f⟩
  exact representative_index_eq (f.trans e.symm)

/-- The type index of a seven-vertex sample. -/
noncomputable def sampleIndex {X : Type*} (G : SimpleGraph X) (hG : G.CliqueFree 3)
    (S : Finset X) (hS : S.card = 7) : Fin 107 :=
  Classical.choose (unique_induced_class G hG S hS).exists

theorem sampleIndex_iso {X : Type*} (G : SimpleGraph X) (hG : G.CliqueFree 3)
    (S : Finset X) (hS : S.card = 7) :
    Nonempty (representative (sampleIndex G hG S hS) ≃g G.induce (S : Set X)) :=
  Classical.choose_spec (unique_induced_class G hG S hS).exists

#print axioms classify_seven
#print axioms unique_induced_class
#print axioms sampleIndex_iso

end FiniteFlagAtlas
