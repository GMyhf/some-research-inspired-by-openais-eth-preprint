import Paper7.MainUniformClauseRowFile

/-! The ordinary compiler first prints the deterministic OR constraints,
then the single-owner physical copy formula, both with their entire signed
incidence tables. Its output has linear size in the padded clause slots. -/
noncomputable section
namespace Paper7.MainUniform.ClausePrefix.Raw
open CloneIncidence ScheduledLeaf MarkedIncidence NativeDfsControl NativeDfsControl.Files Numbers Labels SumDispatch
theorem bankInput {α:Type} {src:α→Word} (w n:α→ℕ) (f:(x:α)→Fin (n x)→Fin (w x)) (width:N src w) (len:N src n)
    (item:N (key src (n:=n)) (fun z=>(f z.1 z.2).val)):Computes src (fun x=>bank (w x) (n x) (expand (fun j=>(f x j).val))):=by
  apply (Plain.array_ (fun x j=>(f x j).val) (fun x i=>(f x i).isLt.le) width len item).congr;intro x;exact (Plain.block_eq ..).symm
theorem bodyVars:Computes source (fun p=>bank p.U p.P (expand (fun i=>(p.field_ i).1.val))):=
  bankInput U P (fun p i=>(p.field_ i).1) u_ p_ literalFile.first
theorem bodyFactors:Computes source (fun p=>bank p.S p.P (expand (fun i=>(p.address i).1.val))):=
  bankInput S P (fun p i=>(p.address i).1) s_ p_ r_
theorem bitsFrom {α:Type} {src:α→Word} (n:α→ℕ) (f:(x:α)→Fin (n x)→Bool) (size_:N src n)
    (item:Computes (key src (n:=n)) (fun z=>[f z.1 z.2])):Computes src (fun x=>List.ofFn (f x)):=by
  apply (Records.joined_ src n (fun x i=>[f x i]) size_ item).congr;intro x
  simp only [List.ofFn_eq_map]
  generalize List.finRange (n x)=l
  induction l with
  | nil=>rfl
  | cons a l ih=>simp [ih]
theorem signs:Computes source (fun p=>List.ofFn (fun i=>(p.field_ i).2)):=bitsFrom P _ p_ literalFile.second

theorem primaryRows:Computes source (fun p=>Records.serial (List.ofFn p.plain.record)):=by
  let neutral:=pair (entry (none:Option (Fin 0))) (entry (none:Option (Fin 0)))
  have a:Computes source (fun p=>Records.serial (List.ofFn p.primaryFile)):=(copy source).computes.second.second
  have b:=Records.table source (fun p=>1+p.A) (fun _ _=>neutral) (plus (const source 1) a_) (constant _ neutral).computes
  apply (a.append b).congr;intro p
  let get:=fun j:Fin p.n⊕Fin (1+p.A)=>j.elim p.primaryFile (fun _=>neutral)
  have e:List.ofFn p.plain.record=List.ofFn p.primaryFile++List.replicate (1+p.A) neutral:=by
    have project (i:Fin p.U):p.plain.record i=get (finSumFinEquiv.symm i):=by
      obtain ⟨u,rfl⟩:=p.name.surjective i;rcases u with v|j
      · change pair (entry (p.mark (p.name (.inl v)) false)) (entry (p.mark (p.name (.inl v)) true))=get _
        unfold mark;rw [Equiv.symm_apply_apply];change _=get (finSumFinEquiv.symm (finSumFinEquiv (.inl v)));rw [Equiv.symm_apply_apply];rfl
      · unfold Plain.record;change pair (entry (p.mark (p.name (.inr j)) false)) (entry (p.mark (p.name (.inr j)) true))=get _
        unfold mark;rw [Equiv.symm_apply_apply];change _=get (finSumFinEquiv.symm (finSumFinEquiv (.inr _)));rw [Equiv.symm_apply_apply];rfl
    rw [show p.plain.record=(fun j=>get (finSumFinEquiv.symm j)) from funext project,Plain.twoLists]
    change List.ofFn p.primaryFile++List.ofFn (fun _:Fin (1+p.A)=>neutral)=_;rw [List.ofFn_const]
  simp only [List.ofFn_const,e,Records.serial,List.flatMap_append]

theorem compiled:Computes source (Plain.file∘plain):=
  (u_.both (s_.both (p_.both ((arg 3).both (constant source []).computes)))).both ((bodyVars.both bodyFactors).both (signs.both primaryRows))
def physical (p:Raw):Formula:=p.plain.clone
theorem physicalFile:Computes source (Formula.file∘physical):=compiled.then_ (Plain.printed.reindex plain)
theorem value {T:Type} [CommSemiring T] (p:Raw) (w:ℕ→T):markedSum p.physical.var p.physical.fac p.physical.sign p.physical.pin w=p.sum w:=
  (p.plain.costs w).trans (p.fee w)
theorem physicalSize (p:Raw):p.physical.V=p.n+13*(p.c*p.k)+3*p.c+4 ∧ p.physical.F≤2*p.physical.V ∧ p.physical.I≤3*p.physical.V:=by
  constructor
  · change p.U+p.P=_;simp only [U,P,S,A];ring
  · refine ⟨?_,p.physical.sites⟩
    change p.S+(p.U+p.S*3)≤2*(p.U+p.S*3);omega
end Paper7.MainUniform.ClausePrefix.Raw
#print axioms Paper7.MainUniform.ClausePrefix.Raw.physicalFile
#print axioms Paper7.MainUniform.ClausePrefix.Raw.value
