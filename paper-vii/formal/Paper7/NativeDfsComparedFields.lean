import Paper7.NativeDfsLeafMaskFile
/-! Compare and subtract measured public word lengths. Conditional
polynomial printers are selected by a real Boolean result on the one
original source, including cases with empty fields. -/
noncomputable section
namespace Paper7.NativeDfsControl.Files
open NativeDfsControl.Parts NativeDfsNetwork.Directory.Creation.Assemble
open NativePhysicalSlots.Stream NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open PermissionBareRecordRelation CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem difference {α:Type u} (x y:α→Word):
    Prints (fun i=>pair (x i) (y i)) (fun i=>tally ((x i).length-(y i).length)):=by
  let p:=many ((first source).size.minus (second source).size) true
  apply primitive _ _ (tagged source p);intro i
  let xs:=pair (x i) (y i);let n:=xs.length
  have h:=pair_within (original xs) (n+1) (n+1) (Nat.lt_succ_self _) (Nat.lt_succ_self _) p
  apply h.1.trans
  have val_:((first source).size.minus (second source).size).eval (extend (fun _:Fin 1=>n) (x i).length)=(x i).length-(y i).length:=by
    change (first source).size.eval _-(second source).size.eval _=_
    rw [h.2.1.length_,h.2.2.length_]
  dsimp only [p];rw [many_ _ _ _ _ _ _ (by rw [val_];have:=h.2.1.room;omega),val_];rfl

theorem lessThan {α:Type u} (x y:α→Word):
    Prints (fun i=>pair (x i) (y i)) (fun i=>[decide ((x i).length<(y i).length)]):=by
  let q:Rel 2:=.not (.pure_ (.eq ((second source).size.minus (first source).size) (.constant 0)))
  let p:=switch q (literal [true]) (literal [false])
  apply primitive _ _ (tagged source p);intro i
  let xs:=pair (x i) (y i);let n:=xs.length
  have h:=pair_within (original xs) (n+1) (n+1) (Nat.lt_succ_self _) (Nat.lt_succ_self _) p
  apply h.1.trans;dsimp only [p];rw [switch_,literal_,literal_]
  have eq:q.holds (extend (fun _:Fin 1=>n) (x i).length) (memory xs) (n+1) ↔ (x i).length<(y i).length:=by
    change ¬(second source).size.eval _-(first source).size.eval _=0 ↔ _
    rw [h.2.1.length_,h.2.2.length_];omega
  by_cases b:(x i).length<(y i).length
  · rw [if_pos (eq.mpr b),decide_eq_true b]
  · rw [if_neg (fun z=>b (eq.mp z)),decide_eq_false b]

theorem chooseOn {α:Type u} (s out:α→Word) (test:α→Bool)
    (flag:Prints s (fun i=>[test i]))
    (yes:Prints (s∘Subtype.val (p:=fun i=>test i=true)) (out∘Subtype.val))
    (no:Prints (s∘Subtype.val (p:=fun i=>test i=false)) (out∘Subtype.val)):Prints s out:=by
  obtain ⟨D,o,F,A,e,clk,pos⟩:=yes;obtain ⟨R,r,G,B,g,run_,neg⟩:=no
  let left:=fun i=>Fields.bits (F (Fields.word (s i)));let right:=fun i=>Fields.bits (G (Fields.word (s i)))
  have lp:Prints s left:=⟨D,o,F,A,e,clk,fun i=>(Fields.word_bits (F (Fields.word (s i)))).symm⟩
  have rp:Prints s right:=⟨R,r,G,B,g,run_,fun i=>(Fields.word_bits (G (Fields.word (s i)))).symm⟩
  apply (NativeDfsLeaf.MaskFile.choose flag lp rp).congr;intro i;cases b:test i with
  | false=>have h:=neg ⟨i,b⟩;change G (Fields.word (s i))=Fields.word (out i) at h;simp only [Bool.false_eq_true,if_false,right,h,Fields.bits_word]
  | true=>have h:=pos ⟨i,b⟩;change F (Fields.word (s i))=Fields.word (out i) at h;simp only [if_true,left,h,Fields.bits_word]

end Paper7.NativeDfsControl.Files
#print axioms Paper7.NativeDfsControl.Files.chooseOn
