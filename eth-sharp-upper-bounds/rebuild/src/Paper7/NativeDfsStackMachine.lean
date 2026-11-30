import Paper7.NativeDfsStackReplies
import Paper7.NativeDfsMeasuredIteration
/-! One frame operation receives only the current frame. Its actual
reply selects advance, descent, a return to the saved caller, or a
root return. Every surrounding frame stays in the ordinary file. -/
noncomputable section
namespace Paper7.NativeDfsControl.StackFile
open Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem frame (D:Decider) (o:Fin D.k):∃Z:Decider,∃z:Fin Z.k,∃C e:ℕ,∀(r:Response) (t W:ℕ),
    FileCall.Returns D o (Fields.word r.caller) (Fields.word r.event.code) t W →
    let a:=current r.caller r.prior
    let P:=C*(a.length+r.event.code.length+1)^e
    ∃u≤P+t,FileCall.Returns Z z (Fields.word a) (Fields.word r.out) u (P+W):=by
  let src:=fun r:Response=>current r.caller r.prior
  have get:Prints src Response.caller:=(dropOne (fun _:Response=>false) (fun r:Response=>pair r.caller (stack r.prior))).first
  exact callback get decoded D o

/-- A finite evaluation records the finite control's actual three
possible replies. A descent evaluates the child and then its parent
continuation with the returned word at the same stack position. -/
inductive Evaluation (takes:Word→Event→Prop):Word→Word→Type
  | returned {q y}:takes q (.complete y)→Evaluation takes q y
  | advanced {q next y}:takes q (.advance next)→Evaluation takes next y→Evaluation takes q y
  | descended {q child parent arg y}:takes q (.descend child parent)→Evaluation takes child arg→Evaluation takes (resume parent arg) y→Evaluation takes q y

inductive Path (takes:Word→Event→Prop):Word→List Response→Word→Prop
  | empty (w):Path takes w [] w
  | step (r:Response) {rs end_}:takes r.caller r.event→Path takes r.out rs end_→Path takes (current r.caller r.prior) (r::rs) end_

theorem Path.join {takes:Word→Event→Prop} {a b c:Word} {l r:List Response}
    (p:Path takes a l b) (q:Path takes b r c):Path takes a (l++r) c:=by
  induction p with
  | empty=>exact q
  | step s local_ _ ih=>exact .step s local_ (ih q)

def Evaluation.events {takes:Word→Event→Prop} {c y:Word} (ev:Evaluation takes c y) (ss:List Word):List Response:=
  match ev with
  | .returned (q:=q) (y:=v) _=>[⟨.complete v,q,ss⟩]
  | .advanced (q:=q) (next:=v) _ tail=>⟨.advance v,q,ss⟩::tail.events ss
  | .descended (q:=q) (child:=c) (parent:=p) _ inside rest=>⟨.descend c p,q,ss⟩::(inside.events (p::ss)++rest.events ss)

theorem Evaluation.routed {takes:Word→Event→Prop} {c y:Word} (ev:Evaluation takes c y) (ss:List Word):
    Path takes (current c ss) (ev.events ss) ((Event.complete y).message ss):=by
  induction ev generalizing ss with
  | @returned q y h=>exact .step ⟨.complete y,q,ss⟩ h (.empty _)
  | @advanced q next y h _ ih=>exact .step ⟨.advance next,q,ss⟩ h (ih ss)
  | @descended q child parent arg y h _ _ ih ir=>exact .step ⟨.descend child parent,q,ss⟩ h ((ih (parent::ss)).join (ir ss))

def Evaluation.calls {takes:Word→Event→Prop} {c y:Word} (ev:Evaluation takes c y):ℕ:=
  match ev with
  | .returned _=>1
  | .advanced _ u=>u.calls+1
  | .descended _ u v=>u.calls+v.calls+1

theorem Evaluation.length_ {takes:Word→Event→Prop} {c y:Word} (ev:Evaluation takes c y) (ss:List Word):
    (ev.events ss).length=ev.calls:=by
  induction ev generalizing ss with
  | returned _=>rfl
  | advanced _ _ ih=>simp only [events,List.length_cons,ih,calls]
  | descended _ _ _ il ir=>simp only [events,List.length_cons,List.length_append,il,ir,calls]

end Paper7.NativeDfsControl.StackFile
#print axioms Paper7.NativeDfsControl.StackFile.frame
#print axioms Paper7.NativeDfsControl.StackFile.Evaluation.routed
