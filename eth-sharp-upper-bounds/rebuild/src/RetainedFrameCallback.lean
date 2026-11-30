import RetainedFrameGrowth

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open SharpUpper.Canonical.Loop (Computes.selectEmpty computes_trajectory)

private theorem plen (a b : List Bool) : (pair a b).length=2*a.length+1+b.length :=
  SharpUpper.Canonical.pair_length _ _

/-- A byte-level loop state retaining a single physical table, not a
list of jobs with a duplicated table or semantic access to the table. -/
structure Retained (α : Type) (β : α → Type) where
  context : α
  queue : List (β context)
  out : List Bool

def Retained.file {α : Type} {β : α → Type}
    (ctx : α → List Bool) (enc : (a : α) → β a → List Bool) (s : Retained α β) :=
  pair (ctx s.context) (pair (serialInput (enc s.context) s.queue) s.out)
def Retained.source {α : Type} {β : α → Type}
    (ctx : α → List Bool) (enc : (a : α) → β a → List Bool) (s : Retained α β) :=
  false :: s.file ctx enc

def Retained.next {α : Type} {β : α → Type}
    (result : (a : α) → β a → List Bool) (s : Retained α β) :=
  match s.queue with
  | [] => s
  | b::rest => ⟨s.context,rest,s.out++result s.context b⟩

theorem retained_callback {α : Type} {β : α → Type}
    (ctx : α → List Bool) (enc result : (a : α) → β a → List Bool)
    (default : (a : α) → β a)
    (defaultBytes : Prints ctx (fun a=>enc a (default a)))
    (run : Computes (fun p : Σ a, β a=>pair (ctx p.1) (enc p.1 p.2))
      (fun p=>result p.1 p.2)) :
    Computes (Retained.source ctx enc)
      (fun s : Retained α β=>s.queue.isEmpty::(s.next result).file ctx enc) := by
  let src := Retained.source ctx enc
  let job : Retained α β → Σ a, β a := fun s=>⟨s.context,s.queue.headD (default s.context)⟩
  have raw : Prints src (Retained.file ctx enc) := dropOne (fun _=>false) _
  have rem : Prints src (fun s=>serialInput (enc s.context) s.queue) := raw.second.first
  have fields : Prints src (fun s=>pair (enc s.context (job s).2) (serialInput (enc s.context) s.queue.tail)) := by
    apply (rem.ifEmpty ((raw.first.then_ (defaultBytes.reindex (Retained.context (α:=α) (β:=β)))).both (constant src [])) rem).congr
    -- A nonempty physical queue already is a pair; an empty one must
    -- synthesize the encoded default context job. See next stage proof.
    rintro ⟨a,ws,out⟩
    cases ws with
    | nil => rfl
    | cons x xs => simp [job,serialInput,rowBank_cons,plen]
  have setup : Prints src (fun s=>pair (ctx (job s).1) (enc (job s).1 (job s).2)) :=
    raw.first.both fields.first
  have work : Computes src (fun s=>result (job s).1 (job s).2) :=
    setup.computes.then_ (run.reindex job)
  have updated := raw.first.computes.both
    (fields.second.computes.both (raw.second.second.computes.append work))
  have next_ : Computes src (fun s=>(s.next result).file ctx enc) := by
    apply (Computes.selectEmpty rem.computes raw.computes updated).congr
    rintro ⟨a,ws,out⟩
    cases ws with
    | nil => rfl
    | cons x xs => simp [job,Retained.next,Retained.file,serialInput,rowBank_cons,
        plen]
  have flag : Prints src (fun s=>[s.queue.isEmpty]) := by
    apply (rem.ifEmpty (constant src [true]) (constant src [false])).congr
    rintro ⟨a,ws,out⟩
    cases ws with
    | nil => rfl
    | cons x xs => simp [serialInput,rowBank_cons,plen]
  exact flag.computes.append next_

#print axioms retained_callback
end SharpETH.GeneralSender.ClauseBank
