import Paper7.NormalBarrierExposedSupport
import Paper7.NormalBarrierPinnedNetwork
import Paper7.FinitePrecisionExposingWindow

/-! Lift each actual child table entry to its Boolean low bit in ℕ.
The literal natural-number contraction at the source's reflected
positive mesh address counts full surviving assignments bijectively. -/

noncomputable section
namespace Paper7.NormalBarrier.ExposedSupport
open FinitePrecision NativeNetwork NativePackets NativeCauchy SourceSeats ExposureSeats ModeLabels MeshRatio
open DNNF PinnedHost Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {R:Type} [CommRing R] (ψ:R→+*ZMod 2)

def bitLift (v:R) : ℕ := if ψ v≠0 then 1 else 0

theorem lift_residue (v:R) : ((bitLift ψ v:ℕ):ZMod 2)=ψ v := by
  have all:∀a:ZMod 2,a=0 ∨ a=1 := by decide
  rcases all (ψ v) with h|h <;> simp [bitLift,h]

def naturalCount (N:Net R) : ℕ := ∑x:N.E→Bool,(∏v,bitLift ψ (N.lval v x))*∏w,bitLift ψ (N.rval w x)

theorem lifted_prod {A:Type} [Fintype A] (f:A→R) :
    ∏a,bitLift ψ (f a)=if ∀a,ψ (f a)≠0 then 1 else 0 := by
  classical
  by_cases h:∀a,ψ (f a)≠0
  · simp [bitLift,h]
  · obtain ⟨a,bad⟩:=not_forall.mp h
    rw [if_neg h]
    exact prod_eq_zero (mem_univ a) (by simp [bitLift,bad])

theorem lifted_term (N:Net R) (x:N.E→Bool) :
    (∏v,bitLift ψ (N.lval v x))*∏w,bitLift ψ (N.rval w x)=if ψ (term N x)≠0 then 1 else 0 := by
  simp only [lifted_prod,live_iff]
  split <;> split <;> simp_all

theorem natural_card (N:Net R) : naturalCount ψ N=Fintype.card (surviving ψ N) := by
  classical
  simp only [naturalCount,lifted_term,surviving,Fintype.card_subtype,Finset.card_filter]

variable {I:Type} [Fintype I] [LinearOrder I] (G:Graph I) (z:I→Bool)

theorem hard_card :
    Fintype.card {x:Wire G→Bool // ψ (oldFactors (own G) (table G R z) x)≠0}=
      if G.pos z then 1 else 0 := by
  classical
  let a := canonical G z
  have iff (x:Wire G→Bool) : ψ (oldFactors (own G) (table G R z) x)≠0 ↔ x=a∧G.pos z := factors G ψ z x
  rw [Fintype.card_subtype,Finset.card_filter]
  by_cases h:G.pos z <;> simp [iff,h]

variable {k r b n:ℕ}
  (l:Site G→SourceSeats.Word (k+2) r) (c:Wire G→SourceSeats.Word (k+2) r)
  (slots:Wire G×Bool ↪ Segment k r b) (good:∀e,Core (cell (seat (slots e) 0)))
  (classes:∀e,cell (seat (slots e) 0)=originalClass (own G) l c e)
  (pol:Units slots→Bool) (g₀:Fin r) (core:∀v,l v 0=g₀)

abbrev source := child (n:=n) (symbols 0) (show 0<k+2 by omega) (origin (k+2)+1) 0
  (backPack (own G) slots good (table G R z) pol) (backGroups (own G) l c slots good classes (table G R z) pol 0) g₀

include core in
theorem source_count (φ:TruncatedProbeMenu.Base→+*R) :
    naturalCount ψ (source (R:=R) (n:=n) G z l c slots good classes pol g₀)=if G.pos z then 1 else 0 := by
  have ac : Active 0 (origin (k+2)+1) := ⟨0,by rw [plus_node (by omega)]; norm_num⟩
  let P := backPlan (own G) l c slots good classes (table G R z) pol g₀ core
  let e := exposedAssignments (n:=n) (origin (k+2)+1) ψ (own G) (table G R z) pol _ _
    (symbols 0) (by omega) (printed 0) ac P 0 φ
  exact (natural_card ψ _).trans ((Fintype.card_congr e).trans (hard_card ψ G z))

end Paper7.NormalBarrier.ExposedSupport

#print axioms Paper7.NormalBarrier.ExposedSupport.source_count
