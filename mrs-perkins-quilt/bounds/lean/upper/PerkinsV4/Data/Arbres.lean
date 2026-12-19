/- Fichier engendré par `scripts/gen_certificat.py` : ne pas modifier à la main. -/
import PerkinsV4.Data.Branches000
import PerkinsV4.Data.Branches001
import PerkinsV4.Data.Branches002
import PerkinsV4.Data.Branches003
import PerkinsV4.Data.Branches004
import PerkinsV4.Data.Branches005
import PerkinsV4.Data.Branches006
import PerkinsV4.Data.Branches007
import PerkinsV4.Data.Branches008
import PerkinsV4.Data.Branches009
import PerkinsV4.Data.Branches010
import PerkinsV4.Data.Branches011
import PerkinsV4.Data.Branches012
import PerkinsV4.Data.Branches013
import PerkinsV4.Data.Branches014
import PerkinsV4.Data.Branches015
import PerkinsV4.Data.Branches016
import PerkinsV4.Data.Branches017
import PerkinsV4.Data.Branches018
import PerkinsV4.Data.Branches019

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000

namespace Perkins.Cert

def arbre1 : Arbre := .noeud 2 2553240133 (.cons (.noeud 2 2553240133 (.cons (.noeud 2 2553240133 (.cons (a7) (.cons (.noeud 2 2553240133 (.cons (a6) (.cons (a5) (.nil)))) (.nil)))) (.cons (a4) (.nil)))) (.cons (.noeud 2 2553240133 (.cons (a3) (.cons (.noeud 2 2553240133 (.cons (.noeud 2 2553240133 (.cons (a2) (.cons (a1) (.nil)))) (.cons (a0) (.nil)))) (.nil)))) (.nil)))

def arbre2 : Arbre := .noeud 2 3238709511 (.cons (a13) (.cons (.noeud 2 3238709511 (.cons (.noeud 2 3238709511 (.cons (.noeud 2 3238709511 (.cons (a12) (.cons (a11) (.nil)))) (.cons (.noeud 2 3238709511 (.cons (a10) (.cons (a9) (.nil)))) (.nil)))) (.cons (a8) (.nil)))) (.nil)))

def arbre3 : Arbre := .noeud 2 2524263151 (.cons (a15) (.cons (a14) (.nil)))

def arbre4 : Arbre := .noeud 2 3201150560 (.cons (a24) (.cons (.noeud 2 3201150560 (.cons (.noeud 2 3201150560 (.cons (.noeud 2 3201150560 (.cons (.noeud 2 3069763938 (.cons (a23) (.cons (a22) (.nil)))) (.cons (a21) (.nil)))) (.cons (a20) (.nil)))) (.cons (.noeud 2 3201150560 (.cons (.noeud 2 3201150560 (.cons (a19) (.cons (.noeud 2 3069763938 (.cons (a18) (.cons (a17) (.nil)))) (.nil)))) (.cons (a16) (.nil)))) (.nil)))) (.nil)))

/-- Le certificat : pente `15623/10000` pour `h`, potentiels et constante multipliés par `10 ^ 9`. -/
def P : Params := ⟨15623, 10000, 1000000000, 4, 3561620489, [arbre1, arbre2, arbre3, arbre4], by decide, by decide⟩

/-- Majorant des potentiels. -/
def phiMax : ℕ := 3238709511

theorem wf1 : (P.arbre 1).wf 0 = true := by decide +kernel
theorem wf2 : (P.arbre 2).wf 0 = true := by decide +kernel
theorem wf3 : (P.arbre 3).wf 0 = true := by decide +kernel
theorem wf4 : (P.arbre 4).wf 0 = true := by decide +kernel
theorem max1 : (P.arbre 1).maj phiMax 0 1 1 0 0 = true := by decide +kernel
theorem max2 : (P.arbre 2).maj phiMax 0 1 1 0 0 = true := by decide +kernel
theorem max3 : (P.arbre 3).maj phiMax 0 1 1 0 0 = true := by decide +kernel
theorem max4 : (P.arbre 4).maj phiMax 0 1 1 0 0 = true := by decide +kernel

end Perkins.Cert
