/- Fichier engendré par `scripts/gen_certificat.py` : ne pas modifier à la main. -/
import PerkinsV4.Data.Feuilles000
import PerkinsV4.Data.Feuilles001
import PerkinsV4.Data.Feuilles002
import PerkinsV4.Data.Feuilles003
import PerkinsV4.Data.Feuilles004
import PerkinsV4.Data.Feuilles005
import PerkinsV4.Data.Feuilles006
import PerkinsV4.Data.Feuilles007
import PerkinsV4.Data.Feuilles008
import PerkinsV4.Data.Feuilles009
import PerkinsV4.Data.Feuilles010
import PerkinsV4.Data.Feuilles011
import PerkinsV4.Data.Feuilles012
import PerkinsV4.Data.Feuilles013
import PerkinsV4.Data.Feuilles014
import PerkinsV4.Data.Feuilles015
import PerkinsV4.Data.Feuilles016
import PerkinsV4.Data.Feuilles017
import PerkinsV4.Data.Feuilles018
import PerkinsV4.Data.Feuilles019
import PerkinsV4.Data.Feuilles020
import PerkinsV4.Data.Feuilles021
import PerkinsV4.Data.Feuilles022
import PerkinsV4.Data.Feuilles023
import PerkinsV4.Data.Feuilles024
import PerkinsV4.Data.Feuilles025
import PerkinsV4.Data.Feuilles026
import PerkinsV4.Data.Feuilles027
import PerkinsV4.Data.Feuilles028
import PerkinsV4.Data.Feuilles029
import PerkinsV4.Data.Feuilles030
import PerkinsV4.Data.Feuilles031
import PerkinsV4.Data.Feuilles032
import PerkinsV4.Data.Feuilles033
import PerkinsV4.Data.Feuilles034
import PerkinsV4.Data.Feuilles035
import PerkinsV4.Data.Feuilles036
import PerkinsV4.Data.Feuilles037
import PerkinsV4.Data.Feuilles038
import PerkinsV4.Data.Feuilles039
import PerkinsV4.Data.Feuilles040
import PerkinsV4.Data.Feuilles041
import PerkinsV4.Data.Feuilles042
import PerkinsV4.Data.Feuilles043
import PerkinsV4.Data.Feuilles044
import PerkinsV4.Data.Feuilles045
import PerkinsV4.Data.Feuilles046
import PerkinsV4.Data.Feuilles047
import PerkinsV4.Data.Feuilles048
import PerkinsV4.Data.Feuilles049
import PerkinsV4.Data.Feuilles050
import PerkinsV4.Data.Feuilles051
import PerkinsV4.Data.Feuilles052
import PerkinsV4.Data.Feuilles053
import PerkinsV4.Data.Feuilles054
import PerkinsV4.Data.Feuilles055
import PerkinsV4.Data.Feuilles056
import PerkinsV4.Data.Feuilles057
import PerkinsV4.Data.Feuilles058
import PerkinsV4.Data.Feuilles059
import PerkinsV4.Data.Feuilles060
import PerkinsV4.Data.Feuilles061
import PerkinsV4.Data.Feuilles062
import PerkinsV4.Data.Feuilles063
import PerkinsV4.Data.Feuilles064
import PerkinsV4.Data.Feuilles065
import PerkinsV4.Data.Feuilles066
import PerkinsV4.Data.Feuilles067
import PerkinsV4.Data.Feuilles068
import PerkinsV4.Data.Feuilles069
import PerkinsV4.Data.Feuilles070
import PerkinsV4.Data.Feuilles071
import PerkinsV4.Data.Feuilles072
import PerkinsV4.Data.Feuilles073
import PerkinsV4.Data.Feuilles074
import PerkinsV4.Data.Feuilles075
import PerkinsV4.Data.Feuilles076
import PerkinsV4.Data.Feuilles077

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000

namespace Perkins.Cert

theorem tous_append {l l' : List Feuille} {p : Feuille → Bool} (h : l.all p = true) (h' : l'.all p = true) :
    (l ++ l').all p = true := by rw [List.all_append, h, h']; rfl

def f1 : List Feuille := f1_000 ++ (f1_001 ++ (f1_002 ++ (f1_003 ++ (f1_004 ++ (f1_005 ++ (f1_006 ++ (f1_007 ++ (f1_008 ++ (f1_009 ++ (f1_010 ++ (f1_011 ++ (f1_012 ++ (f1_013 ++ (f1_014 ++ (f1_015 ++ (f1_016 ++ (f1_017 ++ (f1_018 ++ (f1_019 ++ (f1_020 ++ (f1_021 ++ (f1_022 ++ (f1_023 ++ (f1_024 ++ (f1_025 ++ (f1_026 ++ (f1_027 ++ (f1_028 ++ (f1_029 ++ (f1_030 ++ (f1_031 ++ (f1_032 ++ (f1_033 ++ (f1_034 ++ (f1_035 ++ (f1_036 ++ (f1_037 ++ (f1_038 ++ (f1_039 ++ (f1_040 ++ (f1_041 ++ (f1_042 ++ (f1_043 ++ (f1_044 ++ (f1_045 ++ (f1_046 ++ (f1_047 ++ (f1_048 ++ (f1_049 ++ (f1_050 ++ (f1_051 ++ (f1_052 ++ (f1_053 ++ (f1_054 ++ (f1_055 ++ (f1_056 ++ (f1_057 ++ (f1_058 ++ (f1_059 ++ (f1_060 ++ (f1_061 ++ (f1_062 ++ (f1_063 ++ (f1_064 ++ (f1_065 ++ (f1_066 ++ (f1_067 ++ (f1_068 ++ (f1_069 ++ (f1_070 ++ (f1_071 ++ (f1_072 ++ (f1_073 ++ (f1_074 ++ (f1_075 ++ (f1_076 ++ (f1_077 ++ (f1_078 ++ (f1_079)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem f1_ok : f1.all (feuilleOK P 1) = true :=
  tous_append f1_000_ok (tous_append f1_001_ok (tous_append f1_002_ok (tous_append f1_003_ok (tous_append f1_004_ok (tous_append f1_005_ok (tous_append f1_006_ok (tous_append f1_007_ok (tous_append f1_008_ok (tous_append f1_009_ok (tous_append f1_010_ok (tous_append f1_011_ok (tous_append f1_012_ok (tous_append f1_013_ok (tous_append f1_014_ok (tous_append f1_015_ok (tous_append f1_016_ok (tous_append f1_017_ok (tous_append f1_018_ok (tous_append f1_019_ok (tous_append f1_020_ok (tous_append f1_021_ok (tous_append f1_022_ok (tous_append f1_023_ok (tous_append f1_024_ok (tous_append f1_025_ok (tous_append f1_026_ok (tous_append f1_027_ok (tous_append f1_028_ok (tous_append f1_029_ok (tous_append f1_030_ok (tous_append f1_031_ok (tous_append f1_032_ok (tous_append f1_033_ok (tous_append f1_034_ok (tous_append f1_035_ok (tous_append f1_036_ok (tous_append f1_037_ok (tous_append f1_038_ok (tous_append f1_039_ok (tous_append f1_040_ok (tous_append f1_041_ok (tous_append f1_042_ok (tous_append f1_043_ok (tous_append f1_044_ok (tous_append f1_045_ok (tous_append f1_046_ok (tous_append f1_047_ok (tous_append f1_048_ok (tous_append f1_049_ok (tous_append f1_050_ok (tous_append f1_051_ok (tous_append f1_052_ok (tous_append f1_053_ok (tous_append f1_054_ok (tous_append f1_055_ok (tous_append f1_056_ok (tous_append f1_057_ok (tous_append f1_058_ok (tous_append f1_059_ok (tous_append f1_060_ok (tous_append f1_061_ok (tous_append f1_062_ok (tous_append f1_063_ok (tous_append f1_064_ok (tous_append f1_065_ok (tous_append f1_066_ok (tous_append f1_067_ok (tous_append f1_068_ok (tous_append f1_069_ok (tous_append f1_070_ok (tous_append f1_071_ok (tous_append f1_072_ok (tous_append f1_073_ok (tous_append f1_074_ok (tous_append f1_075_ok (tous_append f1_076_ok (tous_append f1_077_ok (tous_append f1_078_ok (f1_079_ok)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem f1_cles : memesCles ((P.arbre 1).cles 1 0 0) f1 = true := by decide +kernel

def f2 : List Feuille := f2_000 ++ (f2_001 ++ (f2_002 ++ (f2_003 ++ (f2_004 ++ (f2_005 ++ (f2_006 ++ (f2_007 ++ (f2_008 ++ (f2_009 ++ (f2_010 ++ (f2_011 ++ (f2_012 ++ (f2_013 ++ (f2_014 ++ (f2_015 ++ (f2_016 ++ (f2_017 ++ (f2_018 ++ (f2_019 ++ (f2_020 ++ (f2_021 ++ (f2_022 ++ (f2_023 ++ (f2_024 ++ (f2_025 ++ (f2_026 ++ (f2_027 ++ (f2_028 ++ (f2_029 ++ (f2_030 ++ (f2_031 ++ (f2_032 ++ (f2_033 ++ (f2_034 ++ (f2_035 ++ (f2_036 ++ (f2_037 ++ (f2_038 ++ (f2_039 ++ (f2_040 ++ (f2_041 ++ (f2_042 ++ (f2_043 ++ (f2_044 ++ (f2_045 ++ (f2_046 ++ (f2_047 ++ (f2_048 ++ (f2_049 ++ (f2_050 ++ (f2_051 ++ (f2_052 ++ (f2_053 ++ (f2_054 ++ (f2_055 ++ (f2_056 ++ (f2_057 ++ (f2_058 ++ (f2_059 ++ (f2_060 ++ (f2_061 ++ (f2_062 ++ (f2_063 ++ (f2_064 ++ (f2_065 ++ (f2_066 ++ (f2_067 ++ (f2_068 ++ (f2_069 ++ (f2_070 ++ (f2_071 ++ (f2_072 ++ (f2_073 ++ (f2_074))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem f2_ok : f2.all (feuilleOK P 2) = true :=
  tous_append f2_000_ok (tous_append f2_001_ok (tous_append f2_002_ok (tous_append f2_003_ok (tous_append f2_004_ok (tous_append f2_005_ok (tous_append f2_006_ok (tous_append f2_007_ok (tous_append f2_008_ok (tous_append f2_009_ok (tous_append f2_010_ok (tous_append f2_011_ok (tous_append f2_012_ok (tous_append f2_013_ok (tous_append f2_014_ok (tous_append f2_015_ok (tous_append f2_016_ok (tous_append f2_017_ok (tous_append f2_018_ok (tous_append f2_019_ok (tous_append f2_020_ok (tous_append f2_021_ok (tous_append f2_022_ok (tous_append f2_023_ok (tous_append f2_024_ok (tous_append f2_025_ok (tous_append f2_026_ok (tous_append f2_027_ok (tous_append f2_028_ok (tous_append f2_029_ok (tous_append f2_030_ok (tous_append f2_031_ok (tous_append f2_032_ok (tous_append f2_033_ok (tous_append f2_034_ok (tous_append f2_035_ok (tous_append f2_036_ok (tous_append f2_037_ok (tous_append f2_038_ok (tous_append f2_039_ok (tous_append f2_040_ok (tous_append f2_041_ok (tous_append f2_042_ok (tous_append f2_043_ok (tous_append f2_044_ok (tous_append f2_045_ok (tous_append f2_046_ok (tous_append f2_047_ok (tous_append f2_048_ok (tous_append f2_049_ok (tous_append f2_050_ok (tous_append f2_051_ok (tous_append f2_052_ok (tous_append f2_053_ok (tous_append f2_054_ok (tous_append f2_055_ok (tous_append f2_056_ok (tous_append f2_057_ok (tous_append f2_058_ok (tous_append f2_059_ok (tous_append f2_060_ok (tous_append f2_061_ok (tous_append f2_062_ok (tous_append f2_063_ok (tous_append f2_064_ok (tous_append f2_065_ok (tous_append f2_066_ok (tous_append f2_067_ok (tous_append f2_068_ok (tous_append f2_069_ok (tous_append f2_070_ok (tous_append f2_071_ok (tous_append f2_072_ok (tous_append f2_073_ok (f2_074_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem f2_cles : memesCles ((P.arbre 2).cles 1 0 0) f2 = true := by decide +kernel

def f3 : List Feuille := f3_000 ++ (f3_001 ++ (f3_002 ++ (f3_003 ++ (f3_004 ++ (f3_005 ++ (f3_006 ++ (f3_007 ++ (f3_008 ++ (f3_009 ++ (f3_010 ++ (f3_011 ++ (f3_012 ++ (f3_013 ++ (f3_014 ++ (f3_015 ++ (f3_016 ++ (f3_017 ++ (f3_018 ++ (f3_019 ++ (f3_020 ++ (f3_021 ++ (f3_022 ++ (f3_023 ++ (f3_024 ++ (f3_025 ++ (f3_026 ++ (f3_027 ++ (f3_028 ++ (f3_029 ++ (f3_030 ++ (f3_031 ++ (f3_032 ++ (f3_033 ++ (f3_034))))))))))))))))))))))))))))))))))

theorem f3_ok : f3.all (feuilleOK P 3) = true :=
  tous_append f3_000_ok (tous_append f3_001_ok (tous_append f3_002_ok (tous_append f3_003_ok (tous_append f3_004_ok (tous_append f3_005_ok (tous_append f3_006_ok (tous_append f3_007_ok (tous_append f3_008_ok (tous_append f3_009_ok (tous_append f3_010_ok (tous_append f3_011_ok (tous_append f3_012_ok (tous_append f3_013_ok (tous_append f3_014_ok (tous_append f3_015_ok (tous_append f3_016_ok (tous_append f3_017_ok (tous_append f3_018_ok (tous_append f3_019_ok (tous_append f3_020_ok (tous_append f3_021_ok (tous_append f3_022_ok (tous_append f3_023_ok (tous_append f3_024_ok (tous_append f3_025_ok (tous_append f3_026_ok (tous_append f3_027_ok (tous_append f3_028_ok (tous_append f3_029_ok (tous_append f3_030_ok (tous_append f3_031_ok (tous_append f3_032_ok (tous_append f3_033_ok (f3_034_ok))))))))))))))))))))))))))))))))))

theorem f3_cles : memesCles ((P.arbre 3).cles 1 0 0) f3 = true := by decide +kernel

def f4 : List Feuille := f4_000 ++ (f4_001 ++ (f4_002 ++ (f4_003 ++ (f4_004 ++ (f4_005 ++ (f4_006 ++ (f4_007 ++ (f4_008 ++ (f4_009 ++ (f4_010 ++ (f4_011 ++ (f4_012 ++ (f4_013 ++ (f4_014 ++ (f4_015 ++ (f4_016 ++ (f4_017 ++ (f4_018 ++ (f4_019 ++ (f4_020 ++ (f4_021 ++ (f4_022 ++ (f4_023 ++ (f4_024 ++ (f4_025 ++ (f4_026 ++ (f4_027 ++ (f4_028 ++ (f4_029 ++ (f4_030 ++ (f4_031 ++ (f4_032 ++ (f4_033 ++ (f4_034 ++ (f4_035 ++ (f4_036 ++ (f4_037 ++ (f4_038 ++ (f4_039 ++ (f4_040 ++ (f4_041 ++ (f4_042 ++ (f4_043 ++ (f4_044 ++ (f4_045 ++ (f4_046 ++ (f4_047 ++ (f4_048 ++ (f4_049 ++ (f4_050 ++ (f4_051 ++ (f4_052 ++ (f4_053 ++ (f4_054 ++ (f4_055 ++ (f4_056 ++ (f4_057 ++ (f4_058 ++ (f4_059 ++ (f4_060 ++ (f4_061 ++ (f4_062 ++ (f4_063 ++ (f4_064 ++ (f4_065 ++ (f4_066 ++ (f4_067 ++ (f4_068 ++ (f4_069 ++ (f4_070 ++ (f4_071 ++ (f4_072 ++ (f4_073 ++ (f4_074 ++ (f4_075 ++ (f4_076 ++ (f4_077 ++ (f4_078 ++ (f4_079 ++ (f4_080 ++ (f4_081 ++ (f4_082 ++ (f4_083 ++ (f4_084 ++ (f4_085 ++ (f4_086 ++ (f4_087 ++ (f4_088 ++ (f4_089 ++ (f4_090 ++ (f4_091 ++ (f4_092 ++ (f4_093 ++ (f4_094 ++ (f4_095 ++ (f4_096 ++ (f4_097 ++ (f4_098 ++ (f4_099 ++ (f4_100 ++ (f4_101 ++ (f4_102 ++ (f4_103 ++ (f4_104 ++ (f4_105 ++ (f4_106 ++ (f4_107 ++ (f4_108 ++ (f4_109 ++ (f4_110 ++ (f4_111 ++ (f4_112 ++ (f4_113 ++ (f4_114 ++ (f4_115 ++ (f4_116 ++ (f4_117 ++ (f4_118 ++ (f4_119 ++ (f4_120))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem f4_ok : f4.all (feuilleOK P 4) = true :=
  tous_append f4_000_ok (tous_append f4_001_ok (tous_append f4_002_ok (tous_append f4_003_ok (tous_append f4_004_ok (tous_append f4_005_ok (tous_append f4_006_ok (tous_append f4_007_ok (tous_append f4_008_ok (tous_append f4_009_ok (tous_append f4_010_ok (tous_append f4_011_ok (tous_append f4_012_ok (tous_append f4_013_ok (tous_append f4_014_ok (tous_append f4_015_ok (tous_append f4_016_ok (tous_append f4_017_ok (tous_append f4_018_ok (tous_append f4_019_ok (tous_append f4_020_ok (tous_append f4_021_ok (tous_append f4_022_ok (tous_append f4_023_ok (tous_append f4_024_ok (tous_append f4_025_ok (tous_append f4_026_ok (tous_append f4_027_ok (tous_append f4_028_ok (tous_append f4_029_ok (tous_append f4_030_ok (tous_append f4_031_ok (tous_append f4_032_ok (tous_append f4_033_ok (tous_append f4_034_ok (tous_append f4_035_ok (tous_append f4_036_ok (tous_append f4_037_ok (tous_append f4_038_ok (tous_append f4_039_ok (tous_append f4_040_ok (tous_append f4_041_ok (tous_append f4_042_ok (tous_append f4_043_ok (tous_append f4_044_ok (tous_append f4_045_ok (tous_append f4_046_ok (tous_append f4_047_ok (tous_append f4_048_ok (tous_append f4_049_ok (tous_append f4_050_ok (tous_append f4_051_ok (tous_append f4_052_ok (tous_append f4_053_ok (tous_append f4_054_ok (tous_append f4_055_ok (tous_append f4_056_ok (tous_append f4_057_ok (tous_append f4_058_ok (tous_append f4_059_ok (tous_append f4_060_ok (tous_append f4_061_ok (tous_append f4_062_ok (tous_append f4_063_ok (tous_append f4_064_ok (tous_append f4_065_ok (tous_append f4_066_ok (tous_append f4_067_ok (tous_append f4_068_ok (tous_append f4_069_ok (tous_append f4_070_ok (tous_append f4_071_ok (tous_append f4_072_ok (tous_append f4_073_ok (tous_append f4_074_ok (tous_append f4_075_ok (tous_append f4_076_ok (tous_append f4_077_ok (tous_append f4_078_ok (tous_append f4_079_ok (tous_append f4_080_ok (tous_append f4_081_ok (tous_append f4_082_ok (tous_append f4_083_ok (tous_append f4_084_ok (tous_append f4_085_ok (tous_append f4_086_ok (tous_append f4_087_ok (tous_append f4_088_ok (tous_append f4_089_ok (tous_append f4_090_ok (tous_append f4_091_ok (tous_append f4_092_ok (tous_append f4_093_ok (tous_append f4_094_ok (tous_append f4_095_ok (tous_append f4_096_ok (tous_append f4_097_ok (tous_append f4_098_ok (tous_append f4_099_ok (tous_append f4_100_ok (tous_append f4_101_ok (tous_append f4_102_ok (tous_append f4_103_ok (tous_append f4_104_ok (tous_append f4_105_ok (tous_append f4_106_ok (tous_append f4_107_ok (tous_append f4_108_ok (tous_append f4_109_ok (tous_append f4_110_ok (tous_append f4_111_ok (tous_append f4_112_ok (tous_append f4_113_ok (tous_append f4_114_ok (tous_append f4_115_ok (tous_append f4_116_ok (tous_append f4_117_ok (tous_append f4_118_ok (tous_append f4_119_ok (f4_120_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem f4_cles : memesCles ((P.arbre 4).cles 1 0 0) f4 = true := by decide +kernel

/-- Le certificat est valide. -/
theorem valide : P.Valide := by
  intro j h1 hJ
  have hJ' : j ≤ 4 := hJ
  have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact ⟨wf1, f1, f1_cles, List.all_eq_true.1 f1_ok⟩
  · exact ⟨wf2, f2, f2_cles, List.all_eq_true.1 f2_ok⟩
  · exact ⟨wf3, f3, f3_cles, List.all_eq_true.1 f3_ok⟩
  · exact ⟨wf4, f4, f4_cles, List.all_eq_true.1 f4_ok⟩

theorem phi_le (j : ℕ) (h1 : 1 ≤ j) (hJ : j ≤ P.J) : (P.arbre j).maj phiMax 0 1 1 0 0 = true := by
  have hJ' : j ≤ 4 := hJ
  have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact max1
  · exact max2
  · exact max3
  · exact max4

end Perkins.Cert
