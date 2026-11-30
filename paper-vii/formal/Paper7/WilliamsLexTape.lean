import Paper7.CircuitOracleRawRun
import Paper7.CircuitLanguageExactWidthSharpCells
import Paper7.CircuitWilliamsLexPrefix

/-! A two-tape oracle controller copies a self-delimited header, grows an
explicit prefix on its dedicated query tape and reads the requested bit. -/
namespace Paper7.WilliamsLex
open WordSimulation.MultiTape ReductionLanguages CircuitLanguages.Relativized
open CircuitLanguages.Preparation.CountCompiler.Sharp
abbrev Word:=List Bool
abbrev Key:=Query 5 2 2
abbrev State:=Config 5 2 2
def control (phase:Nat) (b:Bool:=false):Fin 5→Bool:=
  ![decide (phase=1),decide (phase=2),decide (phase=3),decide (phase=4),b]
def act (s:Fin 5→Bool) (di dq:Fin 3) (v:Key→Bool) (w:Option Bool):Action 5 2 2:=
  ⟨s,fun j h=>if j=0 then v (.inr (0,h)) else w.elim (v (.inr (1,h))) (fun b=>occupied b h),
   fun j=>if j=0 then di else dq⟩
def respond (v:Key→Bool) (a:Bool):Action 5 2 2:=
  if v (.inr (0,0)) then act (control 2) 2 2 v (some (!a))
  else act (control 4 (!a)) 1 1 v (some (!a))
def cmd (v:Key→Bool):Command 5 2:=
  if v (.inl 3) then .halt else if v (.inl 2) then .ask (respond v false) (respond v true)
  else if v (.inl 1) then .localOp (act (control 3) 1 1 v (some false))
  else if v (.inl 0) then .localOp (act (control 0) 2 2 v (some (v (.inr (0,0)))))
  else if v (.inr (0,0)) then .localOp (act (control 1) 2 1 v none)
  else .localOp (act (control 2) 2 1 v none)
def machine:CircuitLanguages.Relativized.Machine 5 2 where
  table:=Vector.ofFn (fun i=>cmd (decodeKey i))
  port:=1
  separate:=by decide
  control:=control 0
  accept:=4
def view (s:Fin 5→Bool) (i j:ℤ) (X Y:Word):State:=
  ⟨s,fun k=>if k=0 then i else j,fun k=>if k=0 then wordCell X else wordCell Y⟩
theorem fetched (C:State):machine.command C=cmd (read C):=by
  change (Vector.ofFn _)[(code (WordSimulation.MultiTape.read C)).val]=_
  rw [Vector.getElem_ofFn,decode_code]
theorem perform (s s':Fin 5→Bool) (i j:ℤ) (X Y Y':Word) (di dq:Fin 3) (w:Option Bool)
    (out:alter Y j w=wordCell Y'):
    applyAction (act s' di dq (read (view s i j X Y)) w) (view s i j X Y)=
      view s' (i+displacement di) (j+displacement dq) X Y':=by
  apply config_ext
  · rfl
  · funext k;fin_cases k <;>rfl
  · funext k z h;fin_cases k
    · change (if z=i then wordCell X i h else wordCell X z h)=wordCell X z h
      by_cases at_:z=i <;>simp [at_]
    · have eq:=congrFun (congrFun out z) h
      change (if z=j then w.elim (wordCell Y j h) (fun b=>occupied b h) else wordCell Y z h)=wordCell Y' z h
      by_cases at_:z=j
      · subst z;cases w <;>simpa only [alter,if_true,Option.elim_none,Option.elim_some] using eq
      · simpa only [alter,if_neg at_] using eq
theorem start (W:Word):machine.initial (CircuitLanguages.Fields.word W)=view (control 0) 0 0 W []:=by
  apply config_ext
  · rfl
  · funext k;fin_cases k <;>rfl
  · funext k z h
    fin_cases k
    · change _=wordCell W z h
      rw [canonical]
      simp [Machine.initial,WordSimulation.MultiTape.initial,initialCell,Machine.source,RawWriter.sourceCell,seedValue]
      split_ifs <;>simp_all
    · change _=wordCell [] z h
      simp [Machine.initial,WordSimulation.MultiTape.initial,initialCell,Machine.source,wordCell,blank,seedValue]
theorem scanned (s:Fin 5→Bool) (i j:ℤ) (X Y:Word) (e:ℕ) (sufficient:Y.length≤e):
    machine.scan (view s i j X Y) 0 e=Y:=by
  have empty:(view s i j X Y).tape machine.port ((0+Y.length:ℕ):ℤ) 1=false:=by
    change wordCell Y ((0+Y.length:ℕ):ℤ) 1=false;rw [Nat.zero_add,cell_end];rfl
  rw [←Nat.add_sub_of_le sufficient,machine.scan_blank _ 0 Y.length _ empty]
  calc
    _=List.ofFn (fun j:Fin Y.length=>Y[j.val]):=by
      apply RawWriter.scan_ofFn
      · intro k;change wordCell Y ((0+k.val:ℕ):ℤ) 1=true
        rw [Nat.zero_add,inside_cell Y k.val k.isLt];rfl
      · intro k;change wordCell Y ((0+k.val:ℕ):ℤ) 0=Y[k.val]
        rw [Nat.zero_add,inside_cell Y k.val k.isLt];rfl
    _=Y:=List.ofFn_getElem _
end Paper7.WilliamsLex
#print axioms Paper7.WilliamsLex.scanned
