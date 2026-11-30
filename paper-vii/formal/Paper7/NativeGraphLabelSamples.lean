import Paper7.NativeGraphPacketDensity
import Mathlib.Logic.Equiv.Set

/-! The graph-only label chooser can use exactly four independent word
counters per ordered edge pair. Aliased endpoints consume the same
word, and all unconsulted counters average away with their exact
multiplicities. -/
namespace Paper7.NativeGraphLabels
open MainConditional MainAverage MainLayout PermissionUniversalBundleLabels NativePhysicalSlots.Packing
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {J I K:Type} [Fintype I] [Fintype J] [DecidableEq J] [DecidableEq I] [Fintype K] [Inhabited K]
theorem restrict_mean (f:I→J) (hf:Function.Injective f) (q:(I→K)→ℚ):
    mean (fun u:J→K=>q (fun i=>u (f i)))=mean q:=by
  classical
  let iso:=Equiv.ofInjective f hf
  let e: (J→K)≃(I→K)×({j:J//j∉Set.range f}→K):=
    (Equiv.piEquivPiSubtypeProd (fun j=>j∈Set.range f) (fun _=>K)).trans
      (Equiv.prodCongr (iso.symm.arrowCongr (Equiv.refl K)) (Equiv.refl _))
  let h:((I→K)×({j:J//j∉Set.range f}→K))→ℚ:=fun v=>q v.1
  have eq:mean (fun u:J→K=>q (fun i=>u (f i)))=mean h:=mean_equiv e h
  rw [eq,mean_prod];simp only [h,mean_const]

variable {E V B a:ℕ} (x:Fin E→Fin V) (y:Fin E→Fin B)
local notation "Jx" => Keys (Fin V) (Fin B)
local notation "W" => NativePhysicalSlots.Packing.Label a
def point (i j:Fin E):Fin 4→Jx:=![Sum.inl (x i),Sum.inl (x j),Sum.inr (y i),Sum.inr (y j)]
def pick (i _j:Fin E) (k:Jx):Fin 4:=match k with
  | .inl v=>if v=x i then 0 else 1
  | .inr b=>if b=y i then 2 else 3

theorem pick_at (i j:Fin E) (k:(test (T:=Fin a) (A:=Fin 64) x y (i,j)).scope):
    point x y i j (pick x y i j k.val)=k.val:=by
  have h:k.val=Sum.inl (x i) ∨ k.val=Sum.inl (x j) ∨ k.val=Sum.inr (y i) ∨ k.val=Sum.inr (y j):=by
    simpa only [test,incidenceTest,Finset.mem_insert,Finset.mem_singleton] using k.property
  rcases h with h|h|h|h <;>rw [h]
  · simp [pick,point]
  · by_cases e:x j=x i <;>simp [pick,point,e]
  · simp [pick,point]
  · by_cases e:y j=y i <;>simp [pick,point,e]

def sample (i j:Fin E) (p:State Jx W) (u:Fin 4→W):Prop:=
  (x i=x j ∨ (p (.inl (x i))).getD (u 0)=(p (.inl (x j))).getD (u 1)) ∧
  (y i=y j ∨ (p (.inr (y i))).getD (u 2)=(p (.inr (y j))).getD (u 3))

theorem test_sample (i j:Fin E) (p:State Jx W) (u:Fin 4→W):
    (test x y (i,j)).eval (overlay p (test x y (i,j)).scope (fun k=>u (pick x y i j k.val)))=
      indicator (sample x y i j p u):=by
  classical
  simp only [incidenceTest,div_one,overlay,pick,sample]
  congr 1
  by_cases hx:x j=x i <;>by_cases hy:y j=y i <;>simp [hx,hy] <;>aesop

noncomputable def hits (i j:Fin E) (p:State Jx W):ℕ:=by
  classical
  exact Fintype.card {u:Fin 4→W//sample x y i j p u}

theorem sampled (i j:Fin E) (p:State Jx W):
    (test x y (i,j)).conditional p=(NativeGraphLabels.hits x y i j p:ℚ)/(NativePhysicalSlots.Packing.W a)^4:=by
  classical
  let z:=test (T:=Fin a) (A:=Fin 64) x y (i,j)
  let f:z.scope→Fin 4:=fun k=>pick x y i j k.val
  have inj:Function.Injective f:=by
    intro v w e
    apply Subtype.ext
    exact (pick_at x y i j v).symm.trans ((congrArg (point x y i j) e).trans (pick_at x y i j w))
  have avg:=restrict_mean f inj (fun u:z.scope→W=>z.eval (overlay p z.scope u))
  change _=z.conditional p at avg;rw [←avg]
  simp only [f,z,test_sample]
  rw [mean,sum_indicator_card]
  simp only [hits,Fintype.card_fun,Fintype.card_fin,NativePhysicalSlots.Packing.W]
  push_cast;rfl

end Paper7.NativeGraphLabels
#print axioms Paper7.NativeGraphLabels.sampled
