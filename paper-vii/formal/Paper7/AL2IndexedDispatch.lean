import Paper7.AL2IndexedCell

/-! A single ordinary transition printer reads the opcode, as well
as both small residue inputs and declared precision fields. -/
noncomputable section
namespace Paper7.EffectivePrecision.Indexed
open NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation

def tagged {α:Type} (s:Fin n→α→Files.Word) (v:Fin n×α):Files.Word:=Fields.unary v.1.val++s v.1 v.2

theorem finite_file {α:Type} (n:ℕ) (s o:Fin n→α→Files.Word) (each:∀i,Prints (s i) (o i)):
    Prints (tagged s) (fun p=>o p.1 p.2):=by
  induction n with
  | zero=>exact (constant (tagged s) []).congr (fun p=>Fin.elim0 p.1)
  | succ n ih=>
    let yes:=fun i:Fin n×α=>(i.1.succ,i.2)
    let zero:=fun a:α=>((0:Fin (n+1)),a)
    let sig:=fun p:Fin (n+1)×α=>decide (p.1.val≠0)
    let below:Fin (n+1)×α→Files.Word:=fun p=>Fin.cases (s 0 p.2) (fun j=>Fields.unary j.val++s j.succ p.2) p.1
    have split_:∀p,tagged s p=sig p::below p:=by
      rintro ⟨j,a⟩;refine Fin.cases ?_ (fun k=>?_) j
      · rfl
      · simp [tagged,sig,below,Fields.unary,List.replicate_succ]
    have start:Prints (tagged s) (fun p=>sig p::below p):=(copy _).congr split_
    have flag:=start.then_ (NativeDfsLeaf.MaskFile.takeBit sig below)
    have strip_:=start.then_ (dropOne sig below)
    have L:Prints (tagged s∘zero) (fun p=>o 0 p):= (strip_.reindex zero).then_ (each 0)
    have tail_:=ih (fun j=>s j.succ) (fun j=>o j.succ) (fun j=>each j.succ)
    have R:Prints (tagged s∘yes) (fun p=>o p.1.succ p.2):=(strip_.reindex yes).then_ tail_
    apply partition (tagged s) (fun p=>o p.1 p.2) sig flag zero yes L R
    rintro ⟨j,a⟩;refine Fin.cases ?_ (fun k=>?_) j
    · exact Or.inl ⟨a,rfl,rfl⟩
    · exact Or.inr ⟨(k,a),rfl,by simp [sig]⟩

def decodeKind : Fin 7→Kind:=![.add,.sub,.mul,.inverse,.extend,.shift,.division]
theorem decoded (k:Kind):decodeKind k.code=k:=by cases k <;> rfl

theorem indexed_cell:Prints (fun p:Kind×Data=>raw p.1 p.2) (fun p=>output p.1 p.2):=by
  let s:=fun i:Fin 7=>body (decodeKind i);let o:=fun i:Fin 7=>output (decodeKind i)
  have h:=finite_file 7 s o (fun i=>cell (decodeKind i))
  let m:=fun p:Kind×Data=>(p.1.code,p.2)
  have a:=h.reindex m
  have src:tagged s∘m=(fun p:Kind×Data=>raw p.1 p.2):=by
    funext p;simp only [Function.comp_apply,tagged,m,s,decoded,raw]
  rw [src] at a
  exact a.congr (fun p=>by simp only [Function.comp_apply,m,o,decoded])

end Paper7.EffectivePrecision.Indexed
#print axioms Paper7.EffectivePrecision.Indexed.finite_file
#print axioms Paper7.EffectivePrecision.Indexed.indexed_cell
