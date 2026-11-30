import Paper7.MainUniformCharacters
import Paper7.MainUniformFilterRank

/-! Recover compact group members and the true restricted character coefficients
from the two incidence columns. A physical owner value zero denotes an empty cell. -/
noncomputable section
namespace Paper7.MainUniform.MeasurementFiles
open Scope NativeDfsControl NativeDfsControl.Files Numbers Labels MainLayout Characters
open scoped BigOperators

def block (c:Scope.Source) (t:Fin c.Q) (g:Fin c.r) (v:Fin c.V):Bool:=decide (c.vgroup v t=g)

theorem group_ {α:Type} (s:α→Word) (C:α→Scope.Input) (j:(x:α)→Fin ((C x).V+(C x).F)) (t:(x:α)→Fin (C x).Q)
    (raw:Computes s (fun x=>(C x).file)) (owner_:N s (fun x=>(j x).val)) (node:N s (fun x=>(t x).val)):
    N s (fun x=>((C x).groupAt (j x) (t x)).val):=by
  let ix:=fun x=>finProdFinEquiv (j x,t x)
  let length_:=fun x=>((C x).V+(C x).F)*(C x).Q
  have addr:N s (fun x=>(ix x).val):=plus node (mul (Input.arg s C raw 3) owner_)
  have fit (x:α):expand (C x).slot (ix x).val≤(C x).r:=by
    rw [expanded];exact ((C x).groupAt _ _).isLt.le
  have table:=raw.then_ (Input.printed.reindex C)
  apply (Numbers.read (fun x=>(C x).r) length_ (fun x=>(ix x).val) (fun x=>expand (C x).slot) (fun x=>(ix x).isLt)
    fit (Input.arg s C raw 4) addr table).congr
  intro x;simp only [expanded,Source.slot,ix,Equiv.symm_apply_apply]

theorem block_file {α:Type} (s:α→Word) (C:α→Scope.Input) (t:(x:α)→Fin (C x).Q) (g:(x:α)→Fin (C x).r)
    (raw:Computes s (fun x=>(C x).file)) (node:N s (fun x=>(t x).val)) (group:N s (fun x=>(g x).val)):
    Computes s (fun x=>List.ofFn (block (C x).toSource (t x) (g x))):=by
  let row:=fun z:Σx,Fin (C x).V=>pair (s z.1) (tally z.2.val)
  have old:Computes row (s∘Sigma.fst):=(copy row).computes.first
  let key:=fun z:Σx,Fin (C x).V=>finSumFinEquiv (.inl z.2:Fin (C z.1).V⊕Fin (C z.1).F)
  have idx:N row (fun z=>(key z).val):=(copy row).computes.second
  have labels:=group_ row (C∘Sigma.fst) key (fun z=>t z.1) (old.then_ (raw.reindex Sigma.fst)) idx (old.then_ (node.reindex Sigma.fst))
  apply physical_bits s (fun x=>(C x).V) _ (fun x=>(C x).variable_pos) (Input.arg s C raw 0)
  apply (equals labels (old.then_ (group.reindex Sigma.fst))).congr
  intro z;simp only [block,Fin.val_inj,Function.comp_apply];rfl

section
variable {α:Type} (s:α→Word) (C:α→Scope.Bounded) (b:(x:α)→Walk.L (C x).toSource)
variable (d:(x:α)→Fin (C x).copies) (v:(x:α)→Fin (C x).V) (w:α→ℕ)

theorem push_ (raw:Computes s (fun x=>(C x).raw)) (code_:N s (fun x=>((C x).code (b x)).val))
    (copy_:N s (fun x=>(d x).val)) (var_:N s (fun x=>(v x).val)) (bits:∀x,0<w x) (width:N s w):
    Words.Out s w (fun x=>pushRow ((C x).packing.cells (d x)) (character (b x)) (v x):α→ℤ):=by
  let n:=fun x=>(C x).Size
  let row:=fun z:Σx,Fin (n x)=>pair (s z.1) (tally z.2.val)
  have old:Computes row (s∘Sigma.fst):=(copy row).computes.first
  have src:=old.then_ (raw.reindex Sigma.fst)
  let c:=fun z:Σx,Fin (n x)=>(C z.1).input
  have job:Computes row (fun z=>(c z).job):=src.both (src.then_ (Input.labels_file.reindex c))
  have idx:N row (fun z=>z.2.val):=(copy row).computes.second
  have owner:=Input.owner row c job (fun z=>(d z.1).val) Sigma.snd (old.then_ (copy_.reindex Sigma.fst)) idx
  let y:=fun z:Σx,Fin (n x)=>(C z.1).code.symm z.2
  have yc:N row (fun z=>((c z).code (y z)).val):=idx.congr (fun z=>by simp only [c,y,Bounded.input,Equiv.apply_symm_apply])
  have wr:=old.then_ (width.reindex Sigma.fst)
  have entry:=character_ row c src (fun z=>b z.1) (old.then_ (code_.reindex Sigma.fst)) y yc
    (w∘Sigma.fst) (fun z=>bits z.1) wr
  let f:=fun (x:α) (i:Fin (n x))=>if (C x).cell (d x).val i=some (v x) then (character (b x) ((C x).code.symm i):ℤ) else 0
  have fits:N row (fun z=>(v z.1).val+1):=plus (old.then_ (var_.reindex Sigma.fst)) (const row 1)
  have flags:Flag row (fun z=>(C z.1).cell (d z.1).val z.2=some (v z.1)):=by
    apply (equals owner fits).congr;intro z
    change [decide ((C z.1).ownerNumber (d z.1).val z.2=(v z.1).val+1)]=[decide ((C z.1).cell (d z.1).val z.2=some (v z.1))]
    rw [(C z.1).number];cases (C z.1).cell (d z.1).val z.2 with
    | none=>simp [Table.optionCode]
    | some a=>simp [Table.optionCode,Fin.val_inj]
  have fields:Words.Out row (w∘Sigma.fst) (fun z=>f z.1 z.2):=by
    apply (Taylor.select row (w∘Sigma.fst) _ _ _ flags entry (Taylor.zero_ row _ wr)).congr
    intro z;dsimp only [f,y];simp only [decide_eq_true_eq]
  apply (Words.Fold.apply_ s w n f false bits (fun x=>(C x).size_pos) width (Walk.size_ s (fun x=>(C x).input) raw) fields).congr
  intro x;dsimp only [Bool.false_eq_true,if_false]
  have eq_:(∑i,f x i)=pushRow ((C x).packing.cells (d x)) (character (b x)) (v x):=by
    rw [←(C x).code.sum_comp (f x)];simp only [f,Equiv.symm_apply_apply,pushRow];rfl
  rw [eq_];rfl
end
end Paper7.MainUniform.MeasurementFiles
#print axioms Paper7.MainUniform.MeasurementFiles.block_file
#print axioms Paper7.MainUniform.MeasurementFiles.push_
