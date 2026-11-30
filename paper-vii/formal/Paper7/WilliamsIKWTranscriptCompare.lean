import Paper7.WilliamsIKWTranscriptAuxiliary
import Paper7.WilliamsIKWProtocolGridMachine
import Paper7.WilliamsIKWProtocolWordBits

/-! The obstruction evaluator reads both response boards on every grid
node. It tests for a differing integer entry, evaluates both complete
interpolants at the proposed challenge and compares their integer values. -/
noncomputable section
namespace Paper7.WilliamsIKW.Transcript.Comparison
open WilliamsHierarchy NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitEncoding ReductionLanguages
open MainUniform MainUniform.Numbers MainUniform.SparseLogic SumCheck SumCheck.Grid

def suspect {d:ℕ} (v u:Node d→ℤ) (z:ℤ):Prop:= (∃j,v j≠u j) ∧ Grid.value v z=Grid.value u z

theorem injective (d:ℕ):Function.Injective (Grid.interpolant (d:=d)):=by
  intro v u eq_
  funext j
  have at_:=congrArg (fun P:ZPoly=>P.eval (Grid.point j)) eq_
  change (Grid.interpolant v).eval (Grid.point j)=(Grid.interpolant u).eval (Grid.point j) at at_
  rw [Grid.node,Grid.node] at at_
  exact mul_left_cancel₀ (Grid.scale_ne _) at_

theorem represents {d Q:ℕ} (e:Expr) (a:Strategy) (k:ℕ) (pre:List ℤ) (z:Fin Q) (v u:Node d→ℤ)
    (claimed:a k pre=Grid.interpolant v) (honest_:honest e k pre=Grid.interpolant u):
    suspect v u (z.val:ℤ) ↔ z∈bad Q e a k pre:=by
  unfold bad
  rw [claimed,honest_]
  by_cases eq_:v=u
  · subst u;simp [suspect]
  · rw [if_neg (fun h=>eq_ (injective _ h))]
    have apart:∃j,v j≠u j:=by
      by_contra! h
      exact eq_ (funext h)
    simp [suspect,apart,Grid.evaluation]

theorem readings {d Q:ℕ} (e:Expr) (degree:e.degree≤d) (a:Strategy) (k:ℕ) (pre:List ℤ) (z:Fin Q) (v:Node d→ℤ)
    (claimed:a k pre=Grid.interpolant v):
    suspect v (Grid.readings d e k pre) (z.val:ℤ) ↔ z∈bad Q (Grid.scaled d e) a k pre:=
  represents _ _ _ _ _ _ _ claimed (Grid.readings_exact d e degree k pre).symm

theorem tested {α:Type} {s:α→Word} {d h m b:α→ℕ}
    (F:Grid.Machine.Format s (fun x=>b x+2) d)
    (v u:(x:α)→Node (d x)→ℤ) (z:α→ℤ)
    (left:Words.Out (Grid.Machine.row s d) (fun j=>b j.1+2) (fun j=>v j.1 j.2))
    (right:Words.Out (Grid.Machine.row s d) (fun j=>b j.1+2) (fun j=>u j.1 j.2))
    (point_:Words.Out s (fun x=>b x+2) z)
    (lv:∀x j,Precision.Fits (v x j) (m x)) (ru:∀x j,Precision.Fits (u x j) (m x))
    (cz:∀x,Precision.Fits (z x) (h x)) (nodes:∀x,d x≤h x)
    (room:∀x,Precision.evalBits (d x) (h x) (m x)≤b x):
    Test s (fun x=>suspect (v x) (u x) (z x)):=by
  have short (x:α):m x≤b x:=by
    apply le_trans _ (room x)
    unfold Precision.evalBits;omega
  have item:=WordBits.equal_ (h:=fun j:Grid.Machine.Rows d=>b j.1) left right
    (fun j=>(lv j.1 j.2).more (short j.1)) (fun j=>(ru j.1 j.2).more (short j.1))
  have apart:=SparseLogic.exists_ (plus F.degree (const s 1)) (fun x j=>v x j≠u x j) (SparseLogic.not_ item)
  have first:=Grid.Machine.evaluated F v z left point_
  have second:=Grid.Machine.evaluated F u z right point_
  have equal:=WordBits.equal_ first second
    (fun x=>(Precision.value (v x) (z x) _ _ (lv x) (cz x) (nodes x)).more (room x))
    (fun x=>(Precision.value (u x) (z x) _ _ (ru x) (cz x) (nodes x)).more (room x))
  exact SparseLogic.and_ apart equal

theorem circuit_boundary {α:Type} {s:α→Word} {d:α→ℕ} (v u:(x:α)→Node (d x)→ℤ) (z:α→ℤ)
    (evaluator:Test s (fun x=>suspect (v x) (u x) (z x)))
    (collapse:smallCircuits) {cap:ℕ→ℕ} (poly:PolyBound cap):
    ∃p:Polynomial,∀(n:ℕ) (H:Word) (w:ℕ),H.length+w≤cap n→∃C:Circuit (Fin w),
      C.gates≤p.at_ n ∧ ∀(x:α) (y:Fin w→Bool),H++List.ofFn y=s x→
        (C.eval y=true↔suspect (v x) (u x) (z x)):=by
  obtain ⟨A,ne,actual⟩:=physical_language evaluator
  obtain ⟨p,make⟩:=small_heads collapse A (ne_nexp A ne) cap poly
  refine ⟨p,?_⟩;intro n H w fit
  obtain ⟨C,fee,eval_⟩:=make n H w fit
  refine ⟨C,fee,?_⟩
  intro x y same
  simpa only [same] using (eval_ y).trans (same ▸ actual x)

end Paper7.WilliamsIKW.Transcript.Comparison
#print axioms Paper7.WilliamsIKW.Transcript.Comparison.readings
#print axioms Paper7.WilliamsIKW.Transcript.Comparison.tested
#print axioms Paper7.WilliamsIKW.Transcript.Comparison.circuit_boundary
