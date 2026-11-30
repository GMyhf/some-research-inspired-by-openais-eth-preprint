import Paper7.NativeGraphLabelScore
import Paper7.NativeGraphLeastLabel
import Paper7.NativeGraphPacketConstruction

/-! The chronological state maintained by the actual score machine.
The exact conditional expectation can only decrease at a fresh
vertex. At the last real key this gives the printed collision
estimate for its specific per-vertex labels. -/
noncomputable section
namespace Paper7.NativeGraphLabels
open MainLayout MainConditional MainAverage PermissionUniversalBundleLabels NativePhysicalSlots.Packing
open NativeGraphCounter
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {a E V B:ℕ} (x:Fin E→Fin V) (y:Fin E→Fin B)
local notation "Jx" => Keys (Fin V) (Fin B)
local notation "W" => NativePhysicalSlots.Packing.Label a

def code (a:ℕ) (j:ℕ):NativePhysicalSlots.Packing.Label a:=
  finFunctionFinEquiv.symm ⟨j%NativePhysicalSlots.Packing.W a,Nat.mod_lt _ (by unfold NativePhysicalSlots.Packing.W;positivity)⟩
theorem decode (w:W):code a (finFunctionFinEquiv w).val=w:=by
  apply finFunctionFinEquiv.injective
  rw [code,Equiv.apply_symm_apply];exact Fin.ext (Nat.mod_eq_of_lt (finFunctionFinEquiv w).isLt)

def key (s:Jx):ℕ:=(finSumFinEquiv s).val
theorem key_left (s:Fin V):key (B:=B) (.inl s)=s.val:=rfl
theorem key_right (s:Fin B):key (V:=V) (.inr s)=V+s.val:=rfl

def trial (p:State Jx W) (t c:ℕ) (j:Jx):Option W:=if key j=t then some (code a c) else p j
def prices (p:State Jx W) (t c:ℕ):ℕ:=score x y (trial p t c)
def pickWord (p:State Jx W) (t:ℕ):Fin (NativePhysicalSlots.Packing.W a):=
  winner _ (by unfold NativePhysicalSlots.Packing.W;positivity) (prices x y p t)
def state (a:ℕ):ℕ→State Jx (NativePhysicalSlots.Packing.Label a)
  | 0=>fun _=>none
  | t+1=>let p:=state a t;trial p t (pickWord x y p t).val

theorem blank (t:ℕ) (j:Jx) (future:t≤key j):state x y a t j=none:=by
  induction t with
  | zero=>rfl
  | succ t ih=>change (if key j=t then _ else _)=none;rw [if_neg (by omega)];exact ih (by omega)

theorem preserved (t:ℕ) (j:Jx) (old:key j<t):
    state x y a t j=some (code a (pickWord x y (state x y a (key j)) (key j)).val):=by
  induction t with
  | zero=>omega
  | succ t ih=>
    change (if key j=t then _ else _)=_
    by_cases eq:key j=t
    · rw [if_pos eq,eq]
    · rw [if_neg eq];exact ih (by omega)

theorem decreases (t:ℕ) (bounded:t<V+B):cost (test x y) (state x y a (t+1))≤cost (test x y) (state x y a t):=by
  let j:Jx:=finSumFinEquiv.symm ⟨t,bounded⟩;let p:=state x y a t
  have id:key j=t:=congrArg Fin.val (finSumFinEquiv.apply_symm_apply ⟨t,bounded⟩)
  have fixed (c:ℕ):trial p t c=Function.update p j (some (code a c)):=by
    funext s;by_cases sj:s=j
    · subst s;simp only [trial,id,if_true,Function.update_self]
    · have ne:key s≠t:=fun eq=>sj (finSumFinEquiv.injective (Fin.ext (eq.trans id.symm)))
      rw [trial,if_neg ne,Function.update_of_ne sj]
  let fn:=fun w:W=>cost (test x y) (Function.update p j (some w))
  obtain ⟨w,hw⟩:=exists_le_mean fn
  have lower:=best (prices x y p t) (show 0<NativePhysicalSlots.Packing.W a by unfold NativePhysicalSlots.Packing.W;positivity)
    (finFunctionFinEquiv w).val (finFunctionFinEquiv w).isLt
  have sle:prices x y p t (pickWord x y p t)≤prices x y p t (finFunctionFinEquiv w):=
    le_of_not_gt (fun lt=>lower (Or.inl lt))
  have h:(cost (test x y) (trial p t (pickWord x y p t)))≤fn w:=by
    change _≤cost (test x y) (Function.update p j (some w))
    rw [←decode w,←fixed,same_cost,same_cost]
    exact div_le_div_of_nonneg_right (by exact_mod_cast sle) (by positivity)
  apply h.trans (hw.trans_eq ?_)
  exact cost_step (test x y) p j (blank x y t j (le_of_eq id.symm))

def finalWord (s:Jx):W:=code a (pickWord x y (state x y a (key s)) (key s)).val
def graphTag (a:ℕ) (i:Fin E):Class a:=(finalWord x y (.inl (x i)),finalWord x y (.inr (y i)))

end Paper7.NativeGraphLabels
#print axioms Paper7.NativeGraphLabels.decreases
