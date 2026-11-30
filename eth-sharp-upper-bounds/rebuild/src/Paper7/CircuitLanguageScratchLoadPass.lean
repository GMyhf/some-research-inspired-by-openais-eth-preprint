import Paper7.CircuitLanguageScratchLoad

/-! The complete input record is physically decoded. The work input
head then walks to its left blank and returns to the origin; all
other work tapes remain identically blank. -/
namespace Paper7.CircuitLanguages.Preparation.Scratch.Map
open FiniteControl WordSimulation.MultiTape Relativized Relativized.Counter ReductionLanguages

theorem read_all (D : Decider) (out : Fin D.k) (o : Fin D.k→ℤ) (r : Fin D.q→Bool)
    (l u x tail text : Word) :
    let q:=l++(pairs x++false::tail)
    let h:=input D out
    travel D out (framed (files q text l.length) (loaded h o u) (flags (seen h o (u.length-1))) scan r)
      (framed (files q text (l.length+2*x.length+1)) (loaded h o (u++x)) (flags (seen h o (u++x).length)) seek r)
      (2*x.length+1) := by
  induction x generalizing l u with
  | nil=>simpa [pairs] using delimiter D out o r l u tail text
  | cons b xs ih=>
    have one:=digit D out o r l u (pairs xs++false::tail) text b
    have rest:=ih (l++[true,b]) (u++[b])
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.reduceAdd,List.append_assoc,List.nil_append,List.cons_append,
      Nat.add_sub_cancel,Nat.cast_add,Nat.cast_ofNat] at rest
    have all:=join one rest
    have pos_ : (l.length:ℤ)+2+2*xs.length+1=(l.length:ℤ)+2*(xs.length+1)+1 := by omega
    have time_ : 2+(2*xs.length+1)=2*xs.length+2+1 := by omega
    simpa only [pos_,time_,List.length_append,pairs,List.flatMap_cons,List.cons_append,List.nil_append,List.length_cons,List.append_assoc,
      Nat.mul_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
      (show travel D out _ _ _ from all)

theorem seek_one (D : Decider) (out : Fin D.k) (ex : Store (Fin 2)) (o : Fin D.k→ℤ) (r : Fin D.q→Bool)
    (x : Word) (j : ℤ) (valid : 0≤j ∧ j≤x.length) :
    let h:=input D out
    let B:=loaded h o x
    let F:=flags (seen h o x.length)
    travel D out (framed ex (positioned B (raised h o j)) F seek r)
      (framed ex (positioned B (raised h o (j-1))) F seek r) 1 := by
  let h:=input D out
  let B:=positioned (loaded h o x) (raised h o j)
  let F:=flags (seen h o x.length)
  let v:=scanned (joined ex B F)
  have hit : v (mark h) 0=true := by
    change markBit (o h) (raised h o x.length h) (raised h o j h)=true
    simp [raised,markBit,valid]
  have f : command D out seek r v=some (event seek r v idle (selected h 0) noneMarks) := by
    change (if v (mark h) 0 then _ else _)=_;rw [hit];rfl
  have S:=moved D out ex B F seek seek r r idle (selected h 0) _ f
  have keep : update B.head F noneMarks=F := kept _ _
  have work_ : change B (selected h 0)=positioned (loaded h o x) (raised h o (j-1)) := by
    unfold selected
    rw [show (fun i : Fin D.k=>if i=h then (none:Option Glyph) else none)=fun _=>none by simp,move_only]
    unfold positioned
    congr 1;funext i;by_cases same:i=h <;> simp [B,positioned,raised,same,displacement]
    omega
  simpa only [still,keep,work_] using S

theorem seek_end (D : Decider) (out : Fin D.k) (ex : Store (Fin 2)) (o : Fin D.k→ℤ) (r : Fin D.q→Bool) (x : Word) :
    let h:=input D out
    let B:=loaded h o x
    let F:=flags (seen h o x.length)
    travel D out (framed ex B F seek r) (framed ex (positioned B o) F compute D.control) (x.length+2) := by
  let h:=input D out
  let B:=loaded h o x
  let F:=flags (seen h o x.length)
  let S (j : ℤ):=framed ex (positioned B (raised h o j)) F seek r
  have path (t : ℕ) (room : t≤x.length+1) : travel D out (S x.length) (S (x.length-t)) t := by
    induction t with
    | zero=>simp only [Nat.cast_zero,sub_zero];rfl
    | succ t ih=>
      have walk:=seek_one D out ex o r x (x.length-t) (by omega)
      simpa only [S,Nat.cast_succ,sub_sub] using join (ih (by omega)) walk
  let y:=positioned B (raised h o (-1))
  let v:=scanned (joined ex y F)
  have absent : v (mark h) 0=false := by
    change markBit (o h) (raised h o x.length h) (raised h o (-1) h)=false
    simp [raised,markBit]
  have f : command D out seek r v=some (event compute D.control v idle (selected h 2) noneMarks) := by
    change (if v (mark h) 0 then _ else _)=_;rw [absent];rfl
  have last:=moved D out ex y F seek compute r D.control idle (selected h 2) _ f
  have keep : update y.head F noneMarks=F := kept _ _
  have work_ : change y (selected h 2)=positioned B o := by
    unfold selected
    rw [show (fun i : Fin D.k=>if i=h then (none:Option Glyph) else none)=fun _=>none by simp,move_only]
    unfold positioned;congr 1
    funext i;by_cases same:i=h <;> simp [y,positioned,raised,same,displacement]
  rw [still,keep,work_] at last
  have P:=path (x.length+1) le_rfl
  rw [show (x.length:ℤ)-((x.length+1:ℕ):ℤ)= -1 by omega] at P
  have Q:=join P last
  exact Q

end Paper7.CircuitLanguages.Preparation.Scratch.Map
#print axioms Paper7.CircuitLanguages.Preparation.Scratch.Map.seek_end
