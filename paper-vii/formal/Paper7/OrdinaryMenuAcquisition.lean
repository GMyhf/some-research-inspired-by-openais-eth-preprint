import Paper7.OrdinaryMenuPath
/-! A receiver can branch by any function of its previous observations. A
run only has to terminate on the inputs being compared. We retain the
ordered list of actually requested views in each execution. -/
noncomputable section
namespace Paper7.OrdinaryMenuReceiver
open FinitePrecision
variable {I S:Type} (width:I→ℕ) (value:(i:I)→Bool→Word (width i))

structure View (cap:ℕ) where
  w:ℕ
  f:Bool→Word w
  loss:ℕ
  paths:List (List ℕ)
  wire:Wire width value w f loss paths
  k:ℕ
  fit:k≤w
  allowed:k≤cap

abbrev View.reply {width:I→ℕ} {value:(i:I)→Bool→Word (width i)} {cap:ℕ} (v:View width value cap) (bit:Bool):=narrow v.fit (v.f bit)

structure Receiver (S:Type) (cap:ℕ) where
  finish:S→Option Bool
  view:S→View width value cap
  advance:(s:S)→Word (view s).k→S

namespace Receiver
variable {width value} {cap:ℕ} (D:Receiver width value S cap)

inductive Run (bit:Bool):S→List S→Bool→Prop
  | halt {s b} (done_:D.finish s=some b):Run bit s [] b
  | ask {s rest b} (active:D.finish s=none)
      (more:Run bit (D.advance s ((D.view s).reply bit)) rest b):Run bit s (s::rest) b

theorem first {s tr x} (r: D.Run false s tr x) {ty y} (v:D.Run true s ty y) (diff:x≠y):
    ∃u∈tr,(D.view u).reply false≠(D.view u).reply true:=by
  induction r generalizing ty y with
  | @halt s x done_ =>
    cases v with
    | halt e=>exact False.elim (diff (Option.some.inj (done_.symm.trans e)))
    | ask e _=>rw [done_] at e;contradiction
  | @ask s rest x active more ih=>
    cases v with
    | halt e=>rw [active] at e;contradiction
    | ask hv rv=>
      by_cases eq_:(D.view s).reply false=(D.view s).reply true
      · rw [←eq_] at rv
        obtain ⟨u,mem,ne⟩:=ih rv diff
        exact ⟨u,List.mem_cons_of_mem _ mem,ne⟩
      · exact ⟨s,List.mem_cons_self,eq_⟩

theorem charged {s tr x ty y} (r:D.Run false s tr x) (v:D.Run true s ty y) (diff:x≠y)
    (b:ℕ) (agree:∀i,AgreeAt b (value i)):
    ∃u∈tr,∃path∈(D.view u).paths,b<(D.view u).k+path.sum ∧ b+1-cap≤path.sum:=by
  obtain ⟨u,mem,dist⟩:=D.first r v diff
  let q:=D.view u
  obtain ⟨path,hp,exp⟩:=q.wire.distinguishes b agree q.k q.fit dist
  have limit:=q.allowed
  change b<path.sum+(D.view u).k at exp
  change (D.view u).k≤cap at limit
  exact ⟨u,mem,path,hp,by omega,by omega⟩

theorem common {s tr x ty y} (r:D.Run false s tr x) (v:D.Run true s ty y)
    (eq_:∀u∈tr,(D.view u).reply false=(D.view u).reply true):tr=ty ∧ x=y:=by
  induction r generalizing ty y with
  | @halt s x done_ =>
    cases v with
    | halt e=>exact ⟨rfl,Option.some.inj (done_.symm.trans e)⟩
    | ask e _=>rw [done_] at e;contradiction
  | @ask s rest x active more ih=>
    cases v with
    | halt e=>rw [active] at e;contradiction
    | ask hv rv=>
      rw [←eq_ s List.mem_cons_self] at rv
      obtain ⟨same,end_⟩:=ih rv (fun u h=>eq_ u (List.mem_cons_of_mem _ h))
      exact ⟨congrArg (s::·) same,end_⟩

theorem low_only {s tr x ty y} (r:D.Run false s tr x) (v:D.Run true s ty y)
    (b:ℕ) (agree:∀i,AgreeAt b (value i)) (safe:∀u∈tr,(D.view u).k+(D.view u).loss≤b):
    tr=ty ∧ x=y:=
  D.common r v (fun u h=>(D.view u).wire.low b agree _ _ (safe u h))

end Receiver
end Paper7.OrdinaryMenuReceiver
#print axioms Paper7.OrdinaryMenuReceiver.Receiver.charged
#print axioms Paper7.OrdinaryMenuReceiver.Receiver.low_only
