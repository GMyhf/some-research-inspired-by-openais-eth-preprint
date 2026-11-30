import Paper7.MainUniformScopePreparation
import Paper7.MainUniformScopeBalance

/-! The published group directory records every owner at every time.
Zero-incidence factors are set to group zero by testing all actual
occurrence owner fields in the supplied source. -/
noncomputable section
namespace Paper7.MainUniform.Scope
open MainLayout MainConditional NativeDfsControl NativeDfsControl.Files Numbers Labels
open scoped BigOperators
namespace Source

def touches (c:Source) (k:Fin (c.V+c.F)):ℕ:=∑i:Fin c.I,if c.V+(c.fac i).val=k.val then 1 else 0
def groupAt (c:Source) (k:Fin (c.V+c.F)) (t:Fin c.Q):Fin c.r:=
  if k.val<c.V ∨ 0<c.touches k then c.digit (c.db.labels k) t else 0
def slot (c:Source) (z:Fin ((c.V+c.F)*c.Q)):ℕ:=
  let a:=finProdFinEquiv.symm z
  (c.groupAt a.1 a.2).val
def directory (c:Source):Word:=bank c.r ((c.V+c.F)*c.Q) (expand c.slot)

theorem variable_group (c:Source) (v:Fin c.V) (t:Fin c.Q):
    c.groupAt (finSumFinEquiv (.inl v)) t=c.chosen.1 v t:=by
  have h:(finSumFinEquiv (.inl v:Fin c.V⊕Fin c.F)).val<c.V:=v.isLt
  rw [groupAt,if_pos (Or.inl h)];rfl

theorem factor_group (c:Source) (f:Fin c.F) (t:Fin c.Q):
    c.groupAt (finSumFinEquiv (.inr f)) t=repair c.fac c.chosen.2 f t:=by
  let k:=finSumFinEquiv (.inr f:Fin c.V⊕Fin c.F)
  have id_:k.val=c.V+f.val:=rfl
  have before:¬k.val<c.V:=by rw [id_];omega
  by_cases yes:∃i,c.fac i=f
  · obtain ⟨i,at_⟩:=yes
    have same:c.V+(c.fac i).val=k.val:=by rw [at_,id_]
    have bound:1≤c.touches k:=by
      have z:=Finset.single_le_sum (s:=Finset.univ) (f:=fun j:Fin c.I=>if c.V+(c.fac j).val=k.val then 1 else 0)
        (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
      simpa only [if_pos same] using z
    change c.groupAt k t=_
    rw [groupAt,if_pos (Or.inr (Nat.zero_lt_one.trans_le bound)),repair,if_pos ⟨i,at_⟩];rfl
  · have no:∀i,c.V+(c.fac i).val≠k.val:=by
      intro i e;apply yes;refine ⟨i,Fin.ext ?_⟩;rw [id_] at e;omega
    have no_:c.touches k=0:=Finset.sum_eq_zero (fun i _=>if_neg (no i))
    change c.groupAt k t=_
    rw [groupAt,if_neg (by rw [no_];omega),repair,if_neg yes];rfl
end Source

namespace Input
abbrev DirectoryIndex:=Σc:Input,Fin ((c.V+c.F)*c.Q)
def request (a:DirectoryIndex):Word:=pair (pair a.1.file (a.1.db.state (fun i=>some (a.1.db.labels i)))) (tally a.2.val)
def job (c:Input):Word:=pair c.file (c.db.state (fun i=>some (c.db.labels i)))

theorem touches {α:Type} (s:α→Word) (C:α→Input) (k:(x:α)→Fin ((C x).V+(C x).F))
    (raw:Computes s (fun z=>(C z).file)) (key_:N s (fun z=>(k z).val)):
    N s (fun z=>(C z).touches (k z)):=by
  let row:=fun v:Σx,Fin (C x).I=>pair (s v.1) (tally v.2.val)
  have saved:Computes row (s∘Sigma.fst):=(copy row).computes.first
  have src:=saved.then_ (raw.reindex Sigma.fst)
  have item:=fac_ row (C∘Sigma.fst) src Sigma.snd (copy row).computes.second
  have off:=arg row (C∘Sigma.fst) src 0
  have flag:=equals (plus off item) (saved.then_ (key_.reindex Sigma.fst))
  have z:=chooseN flag (const row 1) (const row 0)
  have h:N row (fun p=>if (C p.1).V+((C p.1).fac p.2).val=(k p.1).val then 1 else 0):=
    z.congr (fun p=>by simp only [decide_eq_true_eq];rfl)
  exact sumFin s (fun x=>(C x).I) (fun x i=>if (C x).V+((C x).fac i).val=(k x).val then 1 else 0)
    (fun x=>(C x).sites) (arg s C raw 2) h

theorem row:N request (fun a=>a.1.slot a.2):=by
  let c:=fun a:DirectoryIndex=>a.1
  let pos:=fun a:DirectoryIndex=>finProdFinEquiv.symm a.2
  have src:Computes request (fun a=>(c a).file):=(copy request).computes.first.first
  have old:Computes request (fun a=>(c a).db.state (fun i=>some ((c a).db.labels i))):=(copy request).computes.first.second
  have vars_:N request (fun a=>(c a).V):=arg request c src 0
  have n:=plus vars_ (arg request c src 1)
  have ks (a:DirectoryIndex):0<(c a).V+(c a).F:=by have h:0<(c a).V:=(c a).variable_pos;omega
  let ids:=split_file request _ _ _ ks (fun a=>(c a).nodes) n (arg request c src 3) (copy request).computes.second
  have pr (a:DirectoryIndex):split ((c a).V+(c a).F) (c a).Q (ks a) (c a).nodes a.2.val=pos a:=split_fin a.2 _ _
  have key_:N request (fun a=>(pos a).1.val):=ids.1.congr (fun a=>congrArg (fun p=>tally p.1.val) (pr a))
  have time:N request (fun a=>(pos a).2.val):=ids.2.congr (fun a=>congrArg (fun p=>tally p.2.val) (pr a))
  have code:=Table.lookup request (fun a=>(c a).db) (fun a i=>some ((c a).db.labels i)) (fun a=>(pos a).1) old (words_ _ c src) key_
  have val_:N request (fun a=>((c a).db.labels (pos a).1).val):=(minus code (const request 1)).congr (fun a=>by simp [Table.optionCode])
  have name:=digit_ request c src _ _ time val_
  have incid:=touches request c (fun a=>(pos a).1) src key_
  have selected:=chooseN (lt_ key_ vars_) name (chooseN (lt_ (const request 0) incid) name (const request 0))
  apply selected.congr;intro a;dsimp only
  change tally (if decide _ then _ else if decide _ then _ else _)=tally (((c a).groupAt (pos a).1 (pos a).2).val)
  simp only [Source.groupAt,decide_eq_true_eq]
  by_cases h:(pos a).1.val<(c a).V
  · simp [h]
  · by_cases t:0<(c a).toSource.touches (pos a).1 <;>simp [h,t]

theorem printed:Computes Input.file (fun c=>c.directory):=by
  have pre:Computes Input.file job:=(copy Input.file).computes.both labels_file
  have src:Computes job Input.file:=(copy job).computes.first
  let n:=plus (arg job id src 0) (arg job id src 1)
  have cnt:=mul n (arg job id src 3)
  have assembled:Computes job (fun c=>c.directory):=tabulate job _ _ (fun c=>c.slot)
    (fun c=>Nat.mul_pos ((c.variable_pos).trans_le (Nat.le_add_right ..)) c.nodes)
    (fun c i=>(c.groupAt (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2).isLt.le) (arg job id src 4) cnt row
  exact pre.then_ assembled
end Input
end Paper7.MainUniform.Scope
#print axioms Paper7.MainUniform.Scope.Source.factor_group
#print axioms Paper7.MainUniform.Scope.Input.printed
