import Paper7.NativeValueModeMasks

/-! A fixed collection of variable-width Boolean assignments occupies
one flat standard witness. The ordinary reader computes its real
prefix offsets from public lengths, and the mathematical split is a
bijection even when individual rows have width zero. -/
noncomputable section
namespace Paper7.NativeValueOracle.PackedRows
open NativeDfsControl NativeDfsControl.Files NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
open scoped BigOperators

variable {α:Type} {k:ℕ} (d:α→Fin k→ℕ)
def width (a:α):ℕ:=∑i,d a i
def offset (a:α) (g:Fin k):ℕ:=∑i:Fin g.val,d a (Fin.castLE g.isLt.le i)
def equivalence (a:α): (Fin (width d a)→Bool)≃((g:Fin k)→Fin (d a g)→Bool):=
  let e:=@finSigmaFinEquiv k (d a)
  {toFun:=fun f g i=>f (e ⟨g,i⟩),invFun:=fun x i=>x (e.symm i).1 (e.symm i).2,
   left_inv:=fun f=>funext (fun i=>congrArg f (e.apply_symm_apply i)),
   right_inv:=fun x=>funext (fun g=>funext (fun i=>congrArg (fun q:Σg,Fin (d a g)=>x q.1 q.2) (e.symm_apply_apply ⟨g,i⟩)))}

theorem sum_file (s:α→Files.Word) (dimensions:∀g,Prints s (fun a=>tally (d a g))):Prints s (fun a=>tally (width d a)):=by
  induction k with
  | zero=>apply (constant s []).congr;intro a;simp [width,tally]
  | succ k ih=>
    apply ((dimensions 0).tallyAdd (ih (fun a j=>d a j.succ) (fun j=>dimensions j.succ))).congr
    intro a;apply congrArg tally;exact (Fin.sum_univ_succ (d a)).symm

theorem offset_file (s:α→Files.Word) (dimensions:∀g,Prints s (fun a=>tally (d a g))) (g:Fin k):
    Prints s (fun a=>tally (offset d a g)):=
  sum_file (fun a (i:Fin g.val)=>d a (Fin.castLE g.isLt.le i)) s (fun i=>dimensions (Fin.castLE g.isLt.le i))

abbrev Row (a:α):=Fin (width d a)→Bool
abbrev W:=Σa,Row d a
def file (s:α→Files.Word) (w:W d):Files.Word:=pair (s w.1) (List.ofFn w.2)

theorem chunk (s:α→Files.Word) (dimensions:∀g,Prints s (fun a=>tally (d a g))) (g:Fin k):
    Prints (file d s) (fun m=>List.ofFn (equivalence d m.1 m.2 g)):=by
  let ns:=fun m:W d=>![offset d m.1 g,d m.1 g]
  let src:=file d s
  let p:=copy src
  have dims (j:Fin 2):Prints src (fun m=>tally (ns m j)):=by
    fin_cases j
    · exact p.first.then_ ((offset_file d s dimensions g).reindex Sigma.fst)
    · exact p.first.then_ ((dimensions g).reindex Sigma.fst)
  let xs:=fun m:W d=>List.ofFn m.2
  have pre:=frame src (by decide:2≤252) ns xs dims p.second
  obtain ⟨D,o,f,A,e,clk,got⟩:=PermissionExposedSliceFile.ordinary (.empty:Family 2) (by decide) (.var 0) (.var 1)
  apply pre.raw clk;intro m;apply (got (ns m) (xs m)).trans
  change view (memory (List.ofFn m.2)) (offset d m.1 g) (d m.1 g)=_
  rw [view_ofFn];apply congrArg List.ofFn;funext i
  let l:Fin (width d m.1):=finSigmaFinEquiv ⟨g,i⟩
  have eql:l.val=offset d m.1 g+i.val:=finSigmaFinEquiv_apply _
  change memory (List.ofFn m.2) (↑(offset d m.1 g+i.val):ℤ)=m.2 l
  rw [←eql];exact GlobalParityBareModulusData.read_random m.2 l

end Paper7.NativeValueOracle.PackedRows
#print axioms Paper7.NativeValueOracle.PackedRows.chunk
