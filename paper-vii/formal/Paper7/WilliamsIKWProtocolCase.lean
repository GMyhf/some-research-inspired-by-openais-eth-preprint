import Paper7.WilliamsIKWProtocolPlan
import Paper7.WilliamsIKWProtocolRegisters

/-! A protocol instance reads both purported circuit descriptions from the
actual Merlin bytes. Only the history description is truncated to the
fixed original-length limit. All challenge-dependent intermediate integer
widths are computable unary dimensions. -/
noncomputable section
namespace Paper7.WilliamsIKW.Deployment
open WilliamsHierarchy WilliamsTableau CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsControl NativeDfsControl.Files NativeValueOracle MainUniform MainUniform.Numbers SumCheck
theorem polynomial_file {α:Type} {s:α→Files.Word} {n:α→ℕ} (P:Polynomial) (nn:N s n) :
    N s (fun x=>P.at_ (n x)) := mul (const s P.coefficient) (timesPower P.degree (plus nn (const s 1)))
structure Case where
  x : Input
  Q : ℕ
  positive : 0<Q
  proof : Files.Word
namespace Case
def file (a:Case) : Files.Word := Files.pair (CircuitLanguages.Fields.bits a.x) (Files.pair (tally a.Q) a.proof)
variable {L:Language} (P:Plan L)
def hist (a:Case) := (Transcript.left a.proof).take (P.historySize.at_ a.x.1)
def source (a:Case) := table P.a P.d a.x (hist P a)
def J (a:Case) := Compact.job P.form (source P a)
def horizon (a:Case) := P.rounds.at_ a.x.1
def code (a:Case) := Transcript.right a.proof
def base (a:Case) : Responses.Base :=
  let limits:=P.bounded a.x (hist P a) (by simp [hist])
  ⟨J P a,horizon P a,Registers.M (horizon P a) a.Q,Nat.succ_pos _,limits.1,limits.1.trans limits.2.1⟩
theorem limits (a:Case) : (J P a).n≤(CNFPad.raw (J P a)).length ∧ (CNFPad.raw (J P a)).length≤horizon P a ∧
    (J P a).m≤horizon P a ∧ (Compact.expr (J P a)).degree≤horizon P a ∧
    (total (Compact.expr (J P a)) [] (horizon P a)=0 ↔ Valid a.x ((source P a).history (History.program P.D))) :=
  P.bounded a.x (hist P a) (by simp [hist])
theorem wrong (a:Case) (no:¬L a.x) : (0:ℤ)≠total (Grid.scaled (horizon P a) (Compact.expr (J P a))) [] (horizon P a) := by
  intro zero
  rw [Grid.scaled_total] at zero
  have invalid : ¬Valid a.x ((source P a).history (History.program P.D)) := by
    intro valid
    have run_ := (WilliamsTableau.exact (History.program P.D) a.x (source P a).d (source P a).T (source P a).area).mp ⟨_,valid⟩
    exact no ((P.correct a.x).mp run_)
  exact invalid ((limits P a).2.2.2.2.mp ((mul_eq_zero.mp zero.symm).resolve_left (Grid.scale_ne _)))
theorem length_ : N file (fun a=>a.x.1) :=
  (Capped.totalize (copy file).computes.first).length_.computes.congr (fun a=>congrArg tally (List.length_ofFn (f:=a.x.2)))
theorem q_file : N file Q := (copy file).computes.second.first
theorem horizon_file : N file (horizon P) := polynomial_file P.rounds length_
theorem code_file : Computes file code := (copy file).computes.second.second.then_ (Transcript.right_file.reindex proof)
theorem source_file : Computes file (Instance.source∘source P) := by
  have head:= (copy file).computes.second.second.then_ (Transcript.left_file.reindex proof)
  have capped:Computes file (hist P):=(WilliamsLex.split_file (polynomial_file P.historySize length_) head).first
  have exp_:N file (fun a=>HistoryFile.exponent P.a P.d a.x.1) :=
    mul (const file (P.a+1)) (timesPower (P.d+1) (plus length_ (const file 1)))
  exact exp_.both ((copy file).computes.first.both capped)
theorem job_file : Computes file (fun a=>CNFPad.raw (J P a)) := (source_file P).then_ (P.written.reindex (source P))
theorem height_file {α:Type} {s:α→Files.Word} {r q:α→ℕ} (rr:N s r) (qq:N s q) :
    N s (fun x=>Registers.height (r x) (q x)) :=
  plus (mul rr (plus (mul (const s 3) (plus (plus (plus rr qq) (const s 1)) (const s 2))) (const s 1))) rr
theorem work_file {α:Type} {s:α→Files.Word} {r q:α→ℕ} (rr:N s r) (qq:N s q) :
    N s (fun x=>Registers.H (r x) (q x)) := by
  let R1:=plus rr (const s 1)
  let h:=height_file rr qq
  let m:=plus h (const s 2)
  let coord:=plus (plus rr qq) (const s 1)
  let grid:=plus (plus (plus m (mul rr (mul rr R1))) (mul rr (plus coord (const s 1)))) R1
  exact plus (plus (plus grid (mul R1 (mul rr R1))) h) (const s 3)

end Case
end Paper7.WilliamsIKW.Deployment
#print axioms Paper7.WilliamsIKW.Deployment.Case.wrong
#print axioms Paper7.WilliamsIKW.Deployment.Case.job_file
