import Paper7.NormalBarrierCircuitDegree
import Paper7.NormalBarrierParityWindow

/-! Public source dimensions and a real native exposing allocation
for the ordinary cloned circuit. The chart is chosen before the signs. -/
noncomputable section
namespace Paper7.NormalBarrier.CircuitOrdinary
open SharedCircuit TruthComposition DefinitionalCNF CNFCloning SourceSeats ExposureSeats
open scoped BigOperators Classical
variable {A I:Type} [Fintype A] [Fintype I] (F:CNF A)

def literals {A:Type} (F:CNF A) := (F.map List.length).sum

omit [Fintype A] in
theorem position_count : Fintype.card (Position F)=literals F := by
  rw [Fintype.card_sigma];simp only [Fintype.card_fin]
  rw [←List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map F List.length)

omit [Fintype A] in
theorem literal_bound (w:ℕ) (hw:∀c∈F,c.length≤w) : literals F≤w*F.length := by
  induction F with
  | nil => simp [literals]
  | cons c F ih =>
    have hd:=hw c (List.mem_cons_self ..)
    have ht:=ih (fun c hc=>hw c (List.mem_cons_of_mem _ hc))
    simp only [literals,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at *
    omega

theorem clone_literals : literals (CNFCloning.encode F)=literals F+2*Fintype.card (Clone F) := by
  unfold literals CNFCloning.encode
  rw [List.map_append,List.sum_append]
  congr 1
  · simp only [source,List.map_ofFn,Function.comp_def,List.length_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map F List.length)
  · simp only [cycle,List.map_ofFn,List.sum_ofFn,Function.comp_apply,List.length_cons,List.length_nil,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul];omega

variable (C:Circuit I)

theorem circuit_geometry :
    Fintype.card (E C)≤3*Fintype.card I+38*C.length+9 ∧
    Fintype.card (V C)≤3*Fintype.card I+30*C.length+7 := by
  let F:=baseFormula C
  have size : F.length≤4*C.length+1:=(TruthCNF.output_size C.body C.output).1
  have lits := literal_bound F 3 (TruthCNF.output_size C.body C.output).2
  have clones:=clone_card F
  have rows:=encode_size F
  change Fintype.card (Clone F)=_+literals F at clones
  change (CNFCloning.encode F).length=F.length+_+literals F at rows
  simp only [Fintype.card_sum,Fintype.card_fin] at clones rows
  constructor
  · change Fintype.card (Position (CNFCloning.encode F) ⊕ I)≤_
    rw [Fintype.card_sum,position_count,clone_literals,clones];omega
  · change Fintype.card (Clone F ⊕ (Fin (CNFCloning.encode F).length⊕I))≤_
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,clones,rows];omega

structure Layout (k r b:ℕ) where
  l : V C→SourceSeats.Word (k+2) r
  c : E C→SourceSeats.Word (k+2) r
  slots : E C×Bool ↪ Segment k r b
  good : ∀e,Core (cell (seat (slots e) 0))
  classes : ∀e,cell (seat (slots e) 0)=originalClass (own C) l c e
  g₀ : Fin r
  core : ∀v,l v 0=g₀

theorem public_chart {k r b:ℕ} [Inhabited (Fin r)] (g h:Fin r)
    (density:(Fintype.card (E C×Bool):ℚ)/Fintype.card (MainLayout.Label (Fin k) (Fin r))≤(b*4*2^(k+2):ℕ)/8)
    (variance:(2:ℚ)*Fintype.card (E C×Bool)*3≤(((b*4*2^(k+2):ℕ):ℚ)/8)^2) :
    Nonempty (Layout C k r b) := by
  classical
  obtain ⟨l,c,slots,core,good,classes⟩:=public_allocation (own C) g h 3 (degree_three C) (by decide) density variance
  exact ⟨⟨l,c,slots,good,classes,g,core⟩⟩

end Paper7.NormalBarrier.CircuitOrdinary

#print axioms Paper7.NormalBarrier.CircuitOrdinary.circuit_geometry
#print axioms Paper7.NormalBarrier.CircuitOrdinary.public_chart
