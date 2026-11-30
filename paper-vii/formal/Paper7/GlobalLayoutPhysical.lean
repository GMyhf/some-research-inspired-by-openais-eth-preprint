import Paper7.GlobalLayoutDistinct
import Paper7.GlobalLayoutHost
import Paper7.GlobalLayoutRandomTape

/-! The queried indices are the distinct positive permission pins on the
backwards arcs in the loopless ordinary Hamiltonian file. -/
noncomputable section
namespace Paper7.GlobalLayout.Host
open Cube Query GlobalParityHamiltonianHard GlobalParityHamiltonianPermission HCSwitch PermanentEncoding MeasureTheory
open scoped Classical
abbrev M (a b:ℕ):=(b+1)*(a+1)
def pair (a b:ℕ):Fin (M a b)≃Fin (b+1)×Fin (a+1):=finProdFinEquiv.symm
def paint {a b K:ℕ} (x:Input (M a b) K):Pin a b K:=fun ij j=>x ((pair a b).symm ij,j)
def accepts_ {a b K:ℕ} (x:Input (M a b) K):Prop:=Nonempty (OrdinaryPermissions.model (formula (paint x)))

theorem physical (x:Input (M a b) K):accepts_ x↔wins x:=by
  rw [accepts_,ordinary];constructor
  · rintro ⟨ij,h⟩;exact ⟨(pair a b).symm ij,h⟩
  · rintro ⟨i,h⟩;refine ⟨pair a b i,?_⟩;simpa [paint] using h

def back {a b:ℕ} (ij:Fin (b+1)×Fin (a+1)):Edge (loopless (N a b)):=⟨(right ij.1,left ij.2),by
  apply decide_eq_true;intro e;have h:=congrArg Fin.val e;change a+1+ij.1.val=ij.2.val at h;omega⟩
def pin {a b K:ℕ} (q:Address (M a b) K):OrdinaryPermissions.Pin (Edge (loopless (N a b))) K:=.inr (back (pair a b q.1),q.2)

theorem read_pin {a b K:ℕ} (x:Input (M a b) K) (q:Address (M a b) K):
    OrdinaryPermissions.bits (fun _=>true) (signed (paint x)) (pin q)=x q:=by
  rcases q with ⟨i,j⟩;let ij:=pair a b i
  have cut:B (right ij.1:V a b) ∧ ¬B (left ij.2:V a b):=by
    change a+1≤a+1+ij.1.val ∧ ¬ a+1 ≤ ij.2.val;omega
  change bits (paint x) (right ij.1) (left ij.2) j=_
  rw [bits,dif_pos cut];unfold paint
  have h (proof:_):(⟨(right ij.1:V a b).val-(a+1),proof⟩:Fin (b+1))=ij.1:=by
    apply Fin.ext;change a+1+ij.1.val-(a+1)=ij.1.val;omega
  rw [h];change x ((pair a b).symm (pair a b i),j)=_;rw [Equiv.symm_apply_apply]

theorem pin_injective {a b K:ℕ}:Function.Injective (pin (a:=a) (b:=b) (K:=K)):=by
  intro u v e;let x:Input (M a b) K:=fun q=>decide (q=u)
  have eq:=congrArg (OrdinaryPermissions.bits (fun _=>true) (signed (paint x))) e
  rw [read_pin,read_pin] at eq
  have h:x u=true:=by simp [x]
  exact (of_decide_eq_true (eq ▸ h)).symm

theorem deterministic (pos:0<K) (c:Query.Tree (Address (M a b) K))
    (ok:∀x,output x c=true↔accepts_ x):∃x,¬accepts_ x ∧ (reads x c).card=M a b*K:=by
  obtain ⟨x,h,r⟩:=sharp_distinct pos c (fun x=>(ok x).trans (physical x))
  exact ⟨x,fun h'=>h ((physical x).mp h'),r⟩

theorem numerical (pos:0<K) (c:Reader (Address (M a b) K)) (ok:∀x,c.result x=true↔accepts_ x):
    ∃x,¬accepts_ x ∧ M a b*K≤c.paid x:=by
  obtain ⟨x,h,r⟩:=Reader.realized pos c (fun x=>(ok x).trans (physical x))
  exact ⟨x,fun h'=>h ((physical x).mp h'),r⟩

set_option maxHeartbeats 1200000 in
theorem randomized {Ω:Type} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (c:Ω→Query.Tree (Address (M a b) K)) (law:Measurable (fun w=>actual (c w))) (eps:ℝ) (pos:0<K)
    (err:∀x,if accepts_ x then 1-eps≤∫w,(accepts x (c w):ℝ) ∂μ else (∫w,(accepts x (c w):ℝ) ∂μ)≤eps):
    ∃x,¬accepts_ x ∧ (M a b:ℝ)*(K+1)*(1-2*eps)/2≤∫w,((reads x (c w)).card:ℝ) ∂μ:=by
  have no_ (z:Zeros (M a b) K):¬accepts_ (no z):=by
    intro h;obtain ⟨i,ok⟩:=(physical _).mp h;simpa [no] using ok (z i)
  have yes_ (z:Zeros (M a b) K) (i:Fin (M a b)):accepts_ (yes z i):=(physical _).mpr ⟨i,fun _=>by simp [yes]⟩
  obtain ⟨z,lower⟩:=random_tape μ c law eps pos (fun z=>by simpa [no_ z] using err (no z))
      (fun z i=>by simpa [yes_ z i] using err (yes z i))
  exact ⟨no z,no_ z,lower⟩
end Paper7.GlobalLayout.Host
#print axioms Paper7.GlobalLayout.Host.pin_injective
#print axioms Paper7.GlobalLayout.Host.randomized
#print axioms Paper7.GlobalLayout.Host.numerical
