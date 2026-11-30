import Paper7.CircuitRaceFirstTrace
import Paper7.CircuitRaceOutput

/-! Each candidate is inspected by its actual transition table. A
physical framed-list scan selects the first completed answer. The final
sentinel represents no completed candidate and is always physically present. -/
noncomputable section
namespace Paper7.CircuitRace
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open Scratch.Map (record records media)

def first : List Word→Word
  | []=>[false]
  | x::xs=>if x=[] then first xs else x

def firstRequest : List Word→FirstRecord.Request
  | []=>⟨0,[false],[],by decide⟩
  | x::xs=>if h:x=[] then
      ⟨(firstRequest xs).leading+1,(firstRequest xs).value,(firstRequest xs).tail,(firstRequest xs).nonempty⟩
    else ⟨0,x,records xs++record [false],h⟩

theorem first_source (xs:List Word):(firstRequest xs).source=records xs++record [false]:=by
  induction xs with
  | nil=>simp [firstRequest,FirstRecord.Request.source,records]
  | cons x xs ih=>
    by_cases h:x=[]
    · subst x
      simp only [firstRequest,FirstRecord.Request.source]
      change false::(List.replicate _ false++record (firstRequest xs).value++(firstRequest xs).tail)=_
      rw [show List.replicate (firstRequest xs).leading false++record (firstRequest xs).value++(firstRequest xs).tail=
          records xs++record [false] from ih]
      simp [records,record,Scratch.Map.pairs]
    · simp only [firstRequest,dif_neg h,FirstRecord.Request.source,List.replicate_zero,List.nil_append,
        records,List.flatMap_cons,List.append_assoc]

theorem first_value (xs:List Word):(firstRequest xs).value=first xs:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>by_cases h:x=[] <;>simp [firstRequest,first,h,ih]

theorem computes_source_congr {α:Type u} {s t out:α→Word} (h:Computes s out) (same:∀x,t x=s x):
    Computes t out:=by
  obtain ⟨D,o,A,e,run⟩:=h
  refine ⟨D,o,A,e,?_⟩;intro x
  rw [same x];exact run x

theorem first_computed:Computes (fun xs:List Word=>records xs++record [false]) first:=by
  have h:=FirstRecord.computes.reindex firstRequest
  apply computes_source_congr (h.congr first_value)
  exact fun xs=>(first_source xs).symm

def Configuration.reply (D:Decider) (o:Fin D.k) (s:Configuration D.q D.k):Word:=
  if s.done D then true::s.output o else []

def chosen (D:Decider) (o:Fin D.k):List (Configuration D.q D.k)→Option Word
  | []=>none
  | s::ss=>if s.done D then some (s.output o) else chosen D o ss

def chosenWord (D:Decider) (o:Fin D.k) (ss:List (Configuration D.q D.k)):Word:=
  (chosen D o ss).isSome::(chosen D o ss).getD []

theorem choice_first (D:Decider) (o:Fin D.k) (ss:List (Configuration D.q D.k)):
    first (ss.map (Configuration.reply D o))=chosenWord D o ss:=by
  induction ss with
  | nil=>rfl
  | cons s ss ih=>cases h:s.done D <;>simp [Configuration.reply,first,chosenWord,chosen,h] at *;exact ih

theorem Configuration.reply_printed (D:Decider) (o:Fin D.k):
    Prints Configuration.file (Configuration.reply D o):=
  choose (Configuration.done_file D) ((Configuration.output_printed o).tag true) (constant _ [])

theorem selected (D:Decider) (o:Fin D.k):
    Computes (media Configuration.file) (chosenWord D o):=by
  have collect:=MapFiles.computes_map Configuration.file (Configuration.reply D o) (Configuration.reply_printed D o).computes
  have raw:Computes (media Configuration.file)
      (fun ss:List (Configuration D.q D.k)=>records (ss.map (Configuration.reply D o))++record [false]):=
    collect.append (constant _ (record [false])).computes
  have read:Computes (fun ss:List (Configuration D.q D.k)=>records (ss.map (Configuration.reply D o))++record [false])
      (fun ss=>first (ss.map (Configuration.reply D o))):=first_computed.reindex (List.map (Configuration.reply D o))
  exact (raw.then_ read).congr (choice_first D o)

theorem chosen_none (D:Decider) (o:Fin D.k) (ss:List (Configuration D.q D.k)):
    chosen D o ss=none ↔ ∀s∈ss,s.done D=false:=by
  induction ss with
  | nil=>simp [chosen]
  | cons s ss ih=>cases h:s.done D <;>simp [chosen,h,ih]

theorem chosen_some (D:Decider) (o:Fin D.k) (ss:List (Configuration D.q D.k)) (y:Word):
    chosen D o ss=some y→∃s∈ss,s.done D=true ∧ s.output o=y:=by
  induction ss with
  | nil=>simp [chosen]
  | cons s ss ih=>
    intro h;cases head:s.done D
    · rw [chosen,head,if_neg Bool.false_ne_true] at h
      obtain ⟨t,mem,yes,out⟩:=ih h
      exact ⟨t,List.mem_cons_of_mem _ mem,yes,out⟩
    · rw [chosen,head,if_pos rfl] at h
      exact ⟨s,List.mem_cons_self ..,head,Option.some.inj h⟩

end Paper7.CircuitRace
#print axioms Paper7.CircuitRace.selected
#print axioms Paper7.CircuitRace.chosen_some
