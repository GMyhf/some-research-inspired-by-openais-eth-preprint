import Paper7.MainUniformLabelSampling

/-! The label program builds the initial empty bank and writes a
chosen word back to one key. Every unreplaced value is obtained
from the preceding physical bank. -/
noncomputable section
namespace Paper7.MainUniform.Labels
open NativeDfsControl NativeDfsControl.Files Numbers MainConditional

theorem fill_false (n:ℕ):(tally n).flatMap (fun _=>[false])=List.replicate n false:=by
  rw [←List.map_eq_flatMap,List.map_const'];simp only [tally,List.length_replicate]

theorem store_cell {α:Type} (s:α→Word) (w v:α→ℕ) (fit:∀p,v p≤w p)
    (width:N s w) (value:N s v):Computes s (fun p=>cell (w p) (v p)):=by
  let rest:=fun x=>tally (w x-v x)
  have z:Computes s (fun x=>List.replicate (w x-v x) false):=
    ((minus width value).then_ (substitute rest (fun _=>[false])).computes).congr (fun x=>fill_false _)
  exact (value.append z).congr (fun x=>by simp only [cell,Nat.min_eq_left (fit x)])

theorem tabulate {α:Type} (s:α→Word) (w n:α→ℕ) (f:(p:α)→Fin (n p)→ℕ)
    (pos:∀p,0<n p) (fit:∀p i,f p i≤w p) (width:N s w) (count:N s n)
    (entry:N (fun q:Σp,Fin (n p)=>pair (s q.1) (tally q.2.val)) (fun q=>f q.1 q.2)):
    Computes s (fun p=>bank (w p) (n p) (expand (f p))):=by
  let ctx:=fun q:Σp,Fin (n p)=>pair (s q.1) (tally q.2.val)
  have width_:N ctx (fun q=>w q.1):=(copy ctx).computes.first.then_ (width.reindex Sigma.fst)
  have val_:=store_cell ctx _ _ (fun q=>fit q.1 q.2) width_ entry
  let F:=fun p j=>cell (w p) (expand (f p) j)
  have item:Computes ctx (fun q=>F q.1 q.2.val):=val_.congr (fun q=>by simp only [F,expanded])
  exact ((copy s).computes.both count).then_ (Computes.batch s n F pos item)

namespace Table
theorem keypos (c:Table):0<c.keys:=(Nat.zero_le _).trans_lt (c.key ⟨0,c.tests_pos⟩ 0).isLt

theorem empty_state (c:Table):(c.state (fun _=>none))=List.replicate (c.keys*c.words) false:=by
  let w:=c.words
  have ea (j:ℕ):expand (n:=c.keys) (fun _=>optionCode (none:Option (Fin c.words))) j=0:=by
    unfold expand;split <;>rfl
  have all_ (n:ℕ):NativeMoment.blocks n (fun _=>List.replicate w false)=List.replicate (n*w) false:=by
    induction n with
    | zero=>rw [Nat.zero_mul];rfl
    | succ n ih=>
      rw [show NativeMoment.blocks (n+1) (fun _=>List.replicate w false)=NativeMoment.blocks n (fun _=>List.replicate w false)++List.replicate w false from NativeDfsBatch.next ..,ih,Nat.succ_mul,List.replicate_add]
  change NativeMoment.blocks c.keys (fun j=>cell w (expand _ j))=_
  simp only [ea,cell,Nat.zero_min,tally,List.replicate_zero,List.nil_append,Nat.sub_zero]
  exact all_ c.keys

theorem initial:Prints Table.file (fun c=>c.state (fun _=>none)):=by
  have fields (j:Fin 4):Prints Table.file (fun c=>tally (c.dims j)):=(copy Table.file).first.then_ (tuple_field _ j)
  have length_:Prints Table.file (fun c=>tally (c.keys*c.words)):=Hermite.Layer.multiply_tallies (fields 0) (fields 1)
  apply (length_.then_ (substitute _ (fun _=>[false]))).congr
  intro c;rw [c.empty_state,fill_false]

theorem changed {α:Type} (s:α→Word) (C:α→Table) (p:(x:α)→State (Fin (C x).keys) (Fin (C x).words))
    (k:(x:α)→Fin (C x).keys) (v:(x:α)→Fin (C x).words)
    (file_:Computes s (fun x=>(C x).file)) (old:Computes s (fun x=>(C x).state (p x)))
    (key_:N s (fun x=>(k x).val)) (value:N s (fun x=>(v x).val)):
    Computes s (fun x=>(C x).state (Function.update (p x) (k x) (some (v x)))):=by
  let ctx:=fun z:Σx,Fin (C x).keys=>pair (s z.1) (tally z.2.val)
  have saved:Computes ctx (s∘Sigma.fst):=(copy ctx).computes.first
  have index:N ctx (fun z=>z.2.val):=(copy ctx).computes.second
  have orig:=saved.then_ (old.reindex Sigma.fst)
  have w:N s (fun x=>(C x).words):=ix s C file_ 1
  have prev:=lookup ctx (C∘Sigma.fst) (fun z=>p z.1) Sigma.snd orig (saved.then_ (w.reindex Sigma.fst)) index
  have sel:=equals index (saved.then_ (key_.reindex Sigma.fst))
  have new_:=plus (saved.then_ (value.reindex Sigma.fst)) (const ctx 1)
  have values: N ctx (fun z=>optionCode (Function.update (p z.1) (k z.1) (some (v z.1)) z.2)):=by
    apply (chooseN sel new_ prev).congr;intro z;dsimp only
    by_cases h:z.2=k z.1
    · have hit:Function.update (p z.1) (k z.1) (some (v z.1)) z.2=some (v z.1):=by rw [h,Function.update_self]
      simp only [hit,h,decide_true,if_true,optionCode]
    · simp only [Fin.val_inj,decide_eq_true_eq,if_neg h,Function.update_of_ne h]
  apply tabulate s _ _ _ (fun x=>(C x).keypos) _ w (ix s C file_ 0) values
  intro x i
  cases Function.update (p x) (k x) (some (v x)) i with
  | none=>exact Nat.zero_le _
  | some y=>exact y.isLt
end Table
end Paper7.MainUniform.Labels
#print axioms Paper7.MainUniform.Labels.Table.initial
#print axioms Paper7.MainUniform.Labels.Table.changed
