import Paper7.OrdinaryMenuCountAcquisition
import Paper7.OrdinaryMenuCountSchedule

/-! The threshold and permission components occupy disjoint named
variables. Both sparse arities and the original padding scale apply to
their common physical incidence file before any bits are supplied. -/
noncomputable section
namespace Paper7.OrdinaryMenuThreshold.CountSchedule
open DefinitionalCNF CNFCloning SourceFormula HCSwitch PermanentEncoding HCPermissions
open OrdinaryMenuPermission OrdinaryMenuPublic OrdinaryMenuCore.Padded
open scoped Classical
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

theorem joined_degree (A : CNF X) (B : CNF Y)
    (da : ∀x, occurrences A x≤3) (db : ∀y, occurrences B y≤3) :
    ∀v, occurrences (joined A B) v≤3 := by
  intro v
  rw [joined,occurrences_append,renamed_count,renamed_count]
  cases v with
  | inl x =>
    have zero : B.flatten.countP (fun l=>decide (Sum.inr l.1=(Sum.inl x:X⊕Y)))=0 :=
      List.countP_eq_zero.mpr (fun l _=>by simp)
    simpa only [Sum.inl.injEq,zero,Nat.add_zero] using da x
  | inr y =>
    have zero : A.flatten.countP (fun l=>decide (Sum.inl l.1=(Sum.inr y:X⊕Y)))=0 :=
      List.countP_eq_zero.mpr (fun l _=>by simp)
    simpa only [Sum.inr.injEq,zero,Nat.zero_add] using db y

omit [DecidableEq X] [DecidableEq Y] in
theorem joined_width (A : CNF X) (B : CNF Y)
    (wa : ∀c∈A,c.length≤3) (wb : ∀c∈B,c.length≤3) : ∀c∈joined A B,c.length≤3 := by
  intro c hc
  rcases List.mem_append.mp hc with left|right
  · obtain ⟨q,hq,rfl⟩:=List.mem_map.mp left
    simpa only [List.length_map] using wa q hq
  · obtain ⟨q,hq,rfl⟩:=List.mem_map.mp right
    simpa only [List.length_map] using wb q hq

variable {m K : ℕ} (root : Fin (OrdinaryMenuPermission.N m)) (rep : Edge (Full m) → Fin K) (n : ℕ)
local notation "F₀" => common root rep n
private def emptySigns : HCPermissions.P (K:=K) (Full m)→Bool :=
  OrdinaryPermissions.bits (fun _ : Edge (Full m)=>true)
    (fun e j=>if j=rep e then GlobalParityHamiltonianPermission.gate (fun _ _=>false) e else true)

theorem common_degree : ∀v,occurrences F₀ v≤3 :=
  joined_degree _ _ (OrdinaryMenuThreshold.degree _) (core_degree root (emptySigns rep))

theorem common_width : ∀c∈F₀,c.length≤3 :=
  joined_width _ _ (OrdinaryMenuThreshold.width _) (core_width root (emptySigns rep))

theorem common_size {C : ℕ} (comparable : size (OrdinaryMenuPermission.fixed root rep)≤C*(n+1)) :
    n≤addedSize F₀ ∧ addedSize F₀≤673*(551+C)*(n+1) := by
  have threshold := OrdinaryMenuThreshold.linear_size (fun _ : Fin n=>false)
  have scale := linear F₀ (common_width root rep n)
  have amounts : size F₀ = size (OrdinaryMenuThreshold.fixed n)+size (OrdinaryMenuPermission.fixed root rep) := by
    simp only [size,common,joined,rename,List.length_append,List.length_map,Fintype.card_sum]
    omega
  have left : size (OrdinaryMenuThreshold.fixed n) ≤550*(n+1) := by
    simpa only [size,OrdinaryMenuThreshold.fixed,Nat.add_comm] using threshold.2
  have right : n≤size (OrdinaryMenuThreshold.fixed n) := by
    exact threshold.1.trans (Nat.le_add_left _ _)
  rw [amounts] at scale
  constructor
  · omega
  · apply scale.2.trans
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    rw [Nat.add_mul]
    omega

end Paper7.OrdinaryMenuThreshold.CountSchedule
#print axioms Paper7.OrdinaryMenuThreshold.CountSchedule.common_degree
#print axioms Paper7.OrdinaryMenuThreshold.CountSchedule.common_width
#print axioms Paper7.OrdinaryMenuThreshold.CountSchedule.common_size
