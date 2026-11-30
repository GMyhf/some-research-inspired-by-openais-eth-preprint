import Paper7.WordClassPhysicalArithmetic
import Paper7.MainUniformScanTests
import Paper7.NativeBinaryCompareTemplate

noncomputable section
namespace Paper7.WordClass.Physical
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeBinary WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

theorem lut {α:Type} {s:α→W} {b c:α→Bool} (f:Bool→Bool→Bool) (l:Flag s b) (r:Flag s c) :
    Flag s (fun a=>f (b a) (c a)) := by
  have branch (B:Bool) := NativeDfsLeaf.MaskFile.choose r (constant s [f B true]) (constant s [f B false])
  apply (NativeDfsLeaf.MaskFile.choose l (branch true) (branch false)).congr
  intro a;cases h:b a <;> cases k:c a <;> simp [h,k]

theorem all {α:Type} {s:α→W} {n:α→ℕ} {f:(a:α)→Fin (n a)→Bool}
    (size:Num s n) (one:Flag (indexed s n) (fun p=>f p.1 p.2)) :
    Flag s (fun a=>decide (∀j,f a j=true)) :=
  Capped.totalize (MainUniform.ScanTests.every s n f size.computes one.computes)

theorem any {α:Type} {s:α→W} {n:α→ℕ} {f:(a:α)→Fin (n a)→Bool}
    (size:Num s n) (one:Flag (indexed s n) (fun p=>f p.1 p.2)) :
    Flag s (fun a=>decide (∃j,f a j=true)) := by
  have no := lut (fun b _=>!b) one one
  have al := all (f:=fun a j=>!f a j) size no
  apply (lut (fun b _=>!b) al al).congr
  intro a
  by_cases h : ∃ j,f a j=true
  · obtain ⟨j,hj⟩:=h
    have hn : ¬∀j,f a j=false:=fun eq=>by simpa [hj] using eq j
    simp [hn,show ∃i,f a i=true from ⟨j,hj⟩]
  · have nohit : ∀j,f a j=false:=fun j=>Bool.eq_false_iff.mpr (fun hi=>h ⟨j,hi⟩)
    simp [nohit]

theorem asBits {α:Type} {src:α→W} {w:α→ℕ} {f:(a:α)→WordSimulation.Word (w a)}
    (raw:Prints src (fun a=>List.ofFn (f a))) : WordFP src w (fun a=>bitWord (f a)) := by
  apply raw.congr
  intro a;rw [bits_list,bits_bitWord]

theorem word_bit {α:Type} {src:α→W} {w:α→ℕ} {x:(a:α)→BitVec (w a)} {k:α→ℕ}
    (src_:WordFP src w x) (index:Num src k) : Flag src (fun a=>(x a).getLsbD (k a)) := by
  apply (at_bit (src_.congr (fun a=>bits_list (x a))) index).congr
  intro a
  by_cases h:k a<w a
  · have inside : k a<(List.ofFn (bits (x a))).length:=by simpa only [List.length_ofFn] using h
    simp [List.getElem?_eq_getElem inside,bits]
  · have off : (List.ofFn (bits (x a))).length≤k a:=by simpa only [List.length_ofFn] using Nat.le_of_not_gt h
    simp [List.getElem?_eq_none off,BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_gt h)]

theorem resize {α:Type} {src:α→W} {w k:α→ℕ} {x:(a:α)→BitVec (w a)}
    (raw:WordFP src w x) (width:Num src k) : WordFP src k (fun a=>(x a).setWidth (k a)) := by
  let S:=indexed src k
  have source:Prints S (src∘Sigma.fst):=(copy S).first
  have ix:Num S (fun p=>p.2.val):=(copy S).second
  have bit_:=word_bit (source.then_ (raw.reindex Sigma.fst)) ix
  apply (vector src k (fun a j=>(x a).getLsbD j.val) width bit_).congr
  intro a
  rw [bits_list]
  apply congrArg List.ofFn
  funext j
  simp [bits,j.isLt]

theorem shift {α:Type} {src:α→W} {w k:α→ℕ} {x:(a:α)→BitVec (w a)}
    (raw:WordFP src w x) (distance:Num src k) : WordFP src w (fun a=>(x a) >>> k a) := by
  let S:=indexed src w
  have width:Num src w:=raw.length_.congr (by intro a;simp [wordBits,BitStream.low_length])
  have source:Prints S (src∘Sigma.fst):=(copy S).first
  have ix:Num S (fun p=>p.2.val):=(copy S).second
  have offset:=Capped.totalize (MainUniform.Numbers.plus (source.then_ (distance.reindex Sigma.fst)).computes ix.computes)
  have bit_:=word_bit (source.then_ (raw.reindex Sigma.fst)) offset
  apply (vector src w (fun a j=>(x a).getLsbD (k a+j.val)) width bit_).congr
  intro a;rw [bits_list];apply congrArg List.ofFn;funext j;simp only [bits,BitVec.getLsbD_ushiftRight]

theorem before {α:Type} {src:α→W} {w:α→ℕ} {x y:(a:α)→BitVec (w a)}
    (l:WordFP src w x) (r:WordFP src w y) : Flag src (fun a=>BitVec.ult (x a) (y a)) := by
  let wt:Term 1:=.var 0
  let dst:=wt.plus wt
  let F:=lessTemplate wt (.constant 0) wt dst
  let dims:=fun (a:α) (_:Fin 1)=>w a
  have n:Num src w:=l.length_.congr (by intro a;simp [wordBits,BitStream.low_length])
  have req:=frame src (by decide:1≤252) dims _ (fun _=>n) (l.append r)
  obtain ⟨D,o,f,A,e,clk,out⟩:=PermissionExposedSliceFile.ordinary F (by decide:1≤252) dst (.constant 1)
  apply req.raw clk
  intro a
  apply (out (dims a) _).trans
  let m:=memory (wordBits (x a)++wordBits (y a))
  have pair_:=view_split m 0 (wordBits (x a)) (wordBits (y a)) (memory_view _)
  simp only [wordBits,BitStream.low_length,List.length_nil,Nat.add_zero,Nat.zero_add] at pair_
  rw [show F.rows (dims a)=lessRows (w a) 0 (w a) (w a+w a) from less_template ..]
  change [rows 0 m _ (w a+w a:ℕ)]=_
  exact congrArg List.singleton (less_value (w a) 0 (w a) _ _ _ m (by omega) le_rfl
    (x a).isLt (y a).isLt pair_.1 pair_.2)

end Paper7.WordClass.Physical
#print axioms Paper7.WordClass.Physical.before
#print axioms Paper7.WordClass.Physical.shift
