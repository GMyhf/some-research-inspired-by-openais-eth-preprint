import Paper7.WilliamsIKWProtocolHistoryBoard
import Paper7.WilliamsIKWProtocolCompact
import Paper7.WilliamsIKWTranscriptBoards

/-! The size of the purported original tableau circuit is capped using the
honest-history theorem at the original input length. This cap and the number
of rounds are fixed before the challenge alphabet and Merlin string are
chosen. Every raw string within the cap describes a definite bit function. -/
noncomputable section
namespace Paper7.WilliamsIKW.Deployment
open WilliamsHierarchy WilliamsTableau CircuitLanguages CircuitLanguages.Preparation CountCompiler ReductionLanguages
open NativeDfsControl NativeDfsControl.Files NativeValueOracle MainUniform MainUniform.Numbers CircuitEncoding SumCheck
def table (a d : ℕ) (x : Input) (code : Files.Word) : Instance := { HistoryFile.instance_ a d x with code_:=code }
theorem source_length (a d : ℕ) (x : Input) (code : Files.Word) :
    (table a d x code).source.length=2*HistoryFile.exponent a d x.1+2*x.1+code.length+2 := by
  simp only [table,HistoryFile.instance_,Instance.source,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,
    CircuitLanguages.Fields.bits,List.length_ofFn];omega

structure Plan (L : Language) where
  D : Decider
  a : ℕ
  d : ℕ
  historySize : Polynomial
  rounds : Polynomial
  form : ReductionLanguages.Verifier
  positive : ∀n,0<rounds.at_ n
  correct : ∀x:Input,(History.program D).acceptsWithin x (HistoryFile.instance_ a d x).T ↔ L x
  complete : ∀x:Input,L x → ∃c:Files.Word,c.length≤historySize.at_ x.1 ∧ Valid x ((table a d x c).history (History.program D))
  written : Computes Instance.source (fun I=>CNFPad.raw (Compact.job form I))
  bounded : ∀(x:Input)(c:Files.Word),c.length≤historySize.at_ x.1 →
    let I:=table a d x c;let J:=Compact.job form I;let R:=rounds.at_ x.1
    J.n≤(CNFPad.raw J).length ∧ (CNFPad.raw J).length≤R ∧ J.m≤R ∧
    (Compact.expr J).degree≤R ∧ (total (Compact.expr J) [] R=0 ↔ Valid x (I.history (History.program D)))

theorem word_budget (w g : ℕ→ℕ) (dim:PolyBound w) (fee:PolyBound g) :
    ∃P:Polynomial,∀n,∀{b:ℕ} (c:Circuit (Fin b)),b≤w n→c.gates≤g n→(ExplicitFile.word c).length≤P.at_ n := by
  let F:=fun n => (w n+1)+(g n*(6+2*(w n+g n+3))+4*(w n+g n+3)+1)
  have paid:PolyBound F := by
    unfold F
    repeat' first|exact dim|exact fee|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul
  obtain ⟨A,e,bill⟩:=paid
  refine ⟨⟨A,e⟩,?_⟩;intro n b c width gates_
  apply (WilliamsCertificate.code_size b c).trans (le_trans _ (bill n));unfold F;gcongr

attribute [local irreducible] Compact.job Compact.expr
set_option maxHeartbeats 1800000 in
theorem setup (collapse:smallCircuits) {L:Language} (exp_:EXP L) : Nonempty (Plan L) := by
  obtain ⟨a,d,D,runs⟩:=exp_
  let p:=History.program D
  obtain ⟨K,e,history_⟩:=HistoryFile.for_exp collapse D a d runs
  let len:=fun n=>HistoryFile.exponent a d n+1+(HistoryFile.exponent a d n+2+lanes p)
  have dim:PolyBound len:=by
    unfold len HistoryFile.exponent
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨H,paid⟩:=word_budget len (fun n=>K*(n+1)^e) dim ⟨K,e,fun _=>le_rfl⟩
  obtain ⟨V,writes,spec⟩:=Compact.original p
  obtain ⟨A,b,size_⟩:=writes.size_bound
  have count_:Computes Instance.source (fun I=>tally (Compact.job V I).m) :=
    writes.then_ (CNFPad.count_file.computes.reindex (Compact.job V))
  obtain ⟨B,f,count⟩:=count_.size_bound
  let N:=fun n=>2*HistoryFile.exponent a d n+2*n+H.at_ n+2
  let total_:=fun n=>A*(N n+1)^b+3*B*(N n+1)^f+1
  have regular : PolyBound total_ := by
    have hist : PolyBound H.at_:=⟨H.coefficient,H.degree,fun _=>le_rfl⟩
    unfold total_ N HistoryFile.exponent
    repeat' first|exact hist|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨S,g,budget⟩:=regular
  let R:Polynomial:=⟨S,g⟩
  refine ⟨⟨D,a,d,H,R,V,?_,fun x=>(history_ x).1,?_,writes,?_⟩⟩
  · intro n;exact (Nat.succ_pos _).trans_le (budget n)
  · intro x yes
    obtain ⟨C,small,works⟩:=(history_ x).2
    let c:=ExplicitFile.word C
    refine ⟨c,paid x.1 C le_rfl small,?_⟩
    have win:=works yes
    have bits_:(table a d x c).witness p=C.eval:=Evaluator.listed p _ _ C
    unfold Instance.history;rw [bits_];exact win
  · intro x c small;let I:=table a d x c;let J:=Compact.job V I
    obtain ⟨vars_,degree,test⟩:=spec I
    have src:I.source.length≤N x.1:=by rw [show I.source.length=_ from source_length a d x c];dsimp only [N];omega
    have raw:(CNFPad.raw J).length≤A*(N x.1+1)^b:=(size_ I).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right src 1) _))
    have clauses:J.m≤B*(N x.1+1)^f:=by
      have pr:=count I
      simp only [tally,List.length_replicate] at pr
      exact pr.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right src 1) _))
    have cap:=budget x.1
    change A*(N x.1+1)^b+3*B*(N x.1+1)^f+1≤R.at_ x.1 at cap
    rw [Nat.mul_assoc] at cap
    have max_: (CNFPad.raw J).length≤R.at_ x.1:=by omega
    have cl:J.m≤R.at_ x.1:=by omega
    change (Compact.expr J).degree≤3*J.m at degree
    have deg_:(Compact.expr J).degree≤R.at_ x.1:=degree.trans (by omega)
    have correct_ := test (R.at_ x.1) (vars_.trans max_)
    have inp : CircuitLanguages.Fields.word I.x=x := CircuitLanguages.Fields.word_bits x
    refine ⟨vars_,max_,cl,deg_,correct_.trans ?_⟩
    exact iff_of_eq (congrArg (fun y=>Valid y (I.history p)) inp)
end Paper7.WilliamsIKW.Deployment
#print axioms Paper7.WilliamsIKW.Deployment.setup
