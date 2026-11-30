import Paper7.WilliamsIKWGenSemantics

noncomputable section
namespace Paper7.WilliamsIKW.Generator
open CircuitEncoding CircuitLanguages ReductionLanguages WilliamsHierarchy
open NativeDfsControl NativeDfsControl.Files
variable {p:WilliamsHierarchy.Program} {A k:ℕ} {S:Shape}
def build (r:Question p A k S) (t:Fin (2^Setting.width p A r.setting)→Bool)
    (pr:ProofBytes S r.target.1 r.setting.Q):Guess p A k S:=
  ⟨r,fun i=>if h:i.val<2^Setting.width p A r.setting then t ⟨i.val,h⟩
    else if j:i.val-2^Setting.width p A r.setting<S.proofSize.at_ (r.target.1+r.setting.Q)
    then pr ⟨_,j⟩ else false⟩
theorem initial (r:Question p A k S) (t:Fin (2^Setting.width p A r.setting)→Bool)
    (pr:ProofBytes S r.target.1 r.setting.Q):
    (build r t pr).table=t ∧ (build r t pr).proof_=pr:=by
  let m:=Setting.width p A r.setting
  constructor
  · funext i;change (if h:i.val<2^m then t ⟨i.val,h⟩ else _)=t i;rw [dif_pos (show i.val<2^m from i.isLt)];rfl
  · funext i;have after:¬2^m+i.val<2^m:=by omega
    change (if h:2^m+i.val<2^m then t ⟨_,h⟩ else if j:2^m+i.val-2^m<S.proofSize.at_ (r.target.1+r.setting.Q)
      then pr ⟨_,j⟩ else false)=pr i
    rw [dif_neg after,Nat.add_sub_cancel_left,dif_pos (show i.val<S.proofSize.at_ (r.target.1+r.setting.Q) from i.isLt)];rfl
def decision (pos:0<A) (V D:ReductionLanguages.Verifier) (r:Question p A k S):Prop:=
  ∃w:Fin r.setting.cap→Bool,Guess.good p A k S pos V D ⟨r,w⟩
theorem simulation (p:WilliamsHierarchy.Program) (A k:ℕ) (S:Shape) (pos:0<A) (V D:ReductionLanguages.Verifier):
    ∃L:Language,∃K:ℕ,∃M:WilliamsHierarchy.Program,
      M.Decides L (fun n=>2^(K*(n+1)^5)) ∧
      ∀r:Question p A k S,L (Fields.word r.raw)↔decision pos V D r:=by
  obtain ⟨U,law⟩:=Guess.judge p A k S pos V D
  obtain ⟨K,M,clock⟩:=Universal.longer_machine 5 (by decide) U
  refine ⟨Universal.longer 5 U,K,M,clock,?_⟩;intro r
  change (∃w:Fin (Universal.space 5 r.raw.length)→Bool,Accepts U.decider
      (Fields.word (WilliamsCertificate.disk (Fields.bits (Fields.word r.raw)) (List.ofFn w))))↔_
  rw [Fields.bits_word,Question.size];exact exists_congr (fun w=>law ⟨r,w⟩)
theorem yes {L:Language} (R:Protocol L) {r:Question p A k R.shape} (pos:0<A) (V:ReductionLanguages.Verifier)
    (good:L r.target) (exists_:∃t,Accepts V.decider (Fields.word (WilliamsIKW.sample p A pos r.setting.u t).file)):
    decision pos V R.verifier r:=by
  obtain ⟨t,ht⟩:=exists_;obtain ⟨pr,go⟩:=R.complete r.target good r.setting.Q r.setting.prime_Q.two_le
  let a:=build r t pr
  have parts:=initial r t pr;refine ⟨a.w,?_⟩
  change Accepts V.decider (Fields.word (WilliamsIKW.sample p A pos r.setting.u a.table).file) ∧
    ∀i:Fin (Guess.size a),accepted R.shape R.verifier r.target r.setting.Q a.proof_ (Guess.transcript ⟨a,i⟩)
  rw [show a.table=t from parts.1,show a.proof_=pr from parts.2];exact ⟨ht,fun i=>go _⟩
end Paper7.WilliamsIKW.Generator
#print axioms Paper7.WilliamsIKW.Generator.simulation
#print axioms Paper7.WilliamsIKW.Generator.yes
