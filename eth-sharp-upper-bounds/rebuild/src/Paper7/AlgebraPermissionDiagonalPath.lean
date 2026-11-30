import Paper7.AlgebraPermissionDiagonalFormula
import Paper7.AlgebraPermissionUniversalBundleCore
import Paper7.AlgebraPermissionUniversalWord

/-! All selected segments on a single global ordinary file give
exactly the original edge matrix power. The unselected clause ends
contribute one even when the number of internal vertices is odd. -/
set_option maxHeartbeats 1600000
namespace Paper7.PermissionDiagonalPath
open Finset DefinitionalCNF CNFCloning SourceFormula PermissionUniversalWired PermissionUniversalPath
  PermissionUniversalSoft PermissionDiagonalFormula PermissionDiagonalCNF PermissionDiagonalPorts PermissionDiagonalOrder
open scoped BigOperators Classical
attribute [local instance] Classical.propDecidable
def ends (k:ℕ) (z:Links k):Bool×Bool:=(z (0,false),z (Fin.last k,true))
noncomputable def value (k:ℕ) (z:Links k):ℤ:=(if Stitched z then 1 else 0)*
  ∏j:Fin (k+1),mat (z (j,false)) (z (j,true))

theorem response (k:ℕ) (v:Bool×Bool):
    (∑z:Links k,if ends k z=v then value k z else 0)=(mat^(k+1)) v.1 v.2:=by
  have h:=PermissionUniversalWired.contract mat k (fun u=>if u=v then 1 else 0)
  simp only [ite_mul,one_mul,zero_mul] at h
  rw [sum_eq_single v] at h
  · rw [if_pos rfl] at h
    rw [←h];apply sum_congr rfl;intro z _;unfold value ends
    split_ifs <;> simp_all
  · intro w _ hne;rw [if_neg hne]
  · simp

def spread {E:Type} (k:ℕ):(E→Links k)≃((E×Fin (k+1))×Bool→Bool) where
  toFun z q:=z q.1.1 (q.1.2,q.2)
  invFun z e q:=z ((e,q.1),q.2)
  left_inv _:=rfl
  right_inv _:=rfl

variable {V:Type} [Fintype V] (F:CNF V) (k:ℕ)
local notation "G" => actual F (copies (total F) k)
local notation "A" => Segments F k
local notation "Z" => PermissionDiagonalPins.lifted F k
local notation "W" => PermissionUniversalSoft.formula F

theorem integer:soft (fun z=>PermissionUniversalSoft.formula G (Z z)) mat=soft W (mat^(k+1)):=by
  let score (q:Position F→Bool×Bool):ℤ:=W (PermissionUniversalBundleCore.two.symm q)
  let f (z:A×Bool→Bool):ℤ:=PermissionUniversalSoft.formula G (Z z)*∏a:A,mat (z (a,false)) (z (a,true))
  have init:soft (fun z=>PermissionUniversalSoft.formula G (Z z)) mat=∑z,f z:=by
    unfold soft;apply sum_congr _ (fun _ _=>rfl);ext;simp
  rw [init,←(spread k).sum_comp f]
  calc _=∑z:Position F→Links k,score (ends k∘z)*∏u,value k (z u):=by
         apply sum_congr rfl;intro z _
         unfold f;rw [PermissionDiagonalFormula.formula,Fintype.prod_prod_type]
         unfold value;rw [prod_mul_distrib]
         have old:PermissionDiagonalFormula.boundary F k (spread k z)=PermissionUniversalBundleCore.two.symm (ends k∘z):=by
           funext q;rcases q with ⟨u,s⟩;cases s <;> rfl
         rw [old,mul_assoc];rfl
       _=∑v:Position F→Bool×Bool,score v*∏u,(mat^(k+1)) (v u).1 (v u).2:=by
         have pushed:=PermissionUniversalBoundarySum.push (ends k) (value k) score
         refine Eq.trans ?_ (pushed.trans ?_)
         · apply sum_congr _ (fun _ _=>rfl);ext;simp
         · refine sum_congr (by ext;simp) ?_
           intro v _;apply congrArg (score v*·)
           refine prod_congr (by ext;simp) ?_
           intro u _
           refine Eq.trans ?_ (response k (v u))
           refine sum_congr (by ext;simp) ?_
           intro z _;by_cases h:ends k z=v u <;> simp [h]
       _=_:=by
         unfold soft;rw [←(PermissionUniversalBundleCore.two (E:=Position F)).sum_comp]
         refine sum_congr (by ext;simp) ?_
         intro z _
         change W (PermissionUniversalBundleCore.two.symm (PermissionUniversalBundleCore.two z))*_=_ 
         rw [Equiv.symm_apply_apply];rfl

theorem word (p:ℕ):
    soft (fun z=>PermissionUniversalLocal.weights (sideOwner G) (PermissionUniversalWord.old G p) (Z z))
      (edge (-1:FinitePrecision.Word p))=((soft W (mat^(k+1)):ℤ):FinitePrecision.Word p):=by
  rw [←integer F k]
  let φ:=Int.castRingHom (FinitePrecision.Word p)
  change _=φ _
  rw [mapped];apply congrArg₂ soft
  · funext z;simp [PermissionUniversalLocal.weights,PermissionUniversalWord.old,PermissionUniversalSoft.formula,φ]
  · funext i j;simpa only [mat,map_neg,map_one] using (PermissionUniversalSoft.maps φ (-1:ℤ) i j).symm

#print axioms response
#print axioms integer
#print axioms word
end Paper7.PermissionDiagonalPath
