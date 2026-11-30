import Paper7.CircuitLanguageScratchLoadCells

/-! Actual record loading into the reused machine's input tape. The
sentinel for the record terminator is distinct from each coded bit. -/
namespace Paper7.CircuitLanguages.Preparation.Scratch.Map
open FiniteControl WordSimulation.MultiTape Relativized Relativized.Counter ReductionLanguages

theorem started (D : Decider) (out : Fin D.k) (o : Fin D.k→ℤ) (r : Fin D.q→Bool) (l tail text : Word) (z : Bool) :
    let ex:=files (l++z::tail) text l.length
    travel D out (fresh ex o r) (framed ex (loaded (input D out) o []) (flags (seen (input D out) o 0)) scan r) 1 := by
  let ex:=files (l++z::tail) text l.length
  let v:=scanned (joined ex (blank o) (fun _ _ _=>false))
  have hit : v src 1=true := (raw_here l tail z).2
  have f : command D out initial r v=some (event scan r v idle idle (allMarks true)) := by
    change (if v src 1 then _ else _)=_;rw [hit];rfl
  have path:=moved D out ex (blank o) _ initial scan r r idle idle (allMarks true) f
  have eq : seen (input D out) o 0=single o := by
    unfold seen single;congr 1;funext i;simp [raised]
  have mark_ : update (blank o).head (fun _ _ _=>false) (allMarks true)=flags (single o) := initial_marks o
  simpa only [fresh,still,loaded_nil,mark_,eq] using path

theorem digit (D : Decider) (out : Fin D.k) (o : Fin D.k→ℤ) (r : Fin D.q→Bool)
    (l u tail text : Word) (b : Bool) :
    let q:=l++true::b::tail
    let h:=input D out
    travel D out (framed (files q text l.length) (loaded h o u) (flags (seen h o (u.length-1))) scan r)
      (framed (files q text (l.length+2)) (loaded h o (u++[b])) (flags (seen h o u.length)) scan r) 2 := by
  let q:=l++true::b::tail
  let h:=input D out
  let B:=loaded h o u
  let ex i:=files q text i
  let m:=flags (seen h o (u.length-1))
  let v:=scanned (joined (ex l.length) B m)
  have hit : v src 0=true := (raw_here l (b::tail) true).1
  have f : command D out scan r v=some (event copy r v (external 2 1) idle (markOne h)) := by
    change (if v src 0 then _ else _)=_;rw [hit];rfl
  have S:=moved D out (ex l.length) B m scan copy r r _ idle _ f
  have ext1 (i) : change (ex i) (external 2 1)=ex (i+1) := by dsimp only [ex,files];rw [ex_move];simp [displacement]
  have flags1 : update B.head m (markOne h)=flags (seen h o u.length) := flagged h o u.length
  rw [ext1,still,flags1] at S
  let v':=scanned (joined (ex (l.length+1)) B (flags (seen h o u.length)))
  have eq : (l++[true])++b::tail=q := by simp [q,List.append_assoc]
  have second:= (raw_here (l++[true]) tail b).1
  rw [eq,List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one] at second
  have bit_ : v' src 0=b := second
  have f' : command D out copy r v'=some (event scan r v' (external 2 1) (selected h 2 (some (dataBit b))) noneMarks) := by
    change some (event _ _ _ _ (selected _ 2 (some (dataBit (v' src 0)))) _)=_;rw [bit_]
  have Q:=moved D out (ex (l.length+1)) B _ copy scan r r _ _ _ f'
  have keep : update B.head (flags (seen h o u.length)) noneMarks=flags (seen h o u.length) := kept _ _
  rw [ext1,keep,show change B (selected h 2 (some (dataBit b)))=loaded h o (u++[b]) from pushed ..] at Q
  exact join S Q

theorem delimiter (D : Decider) (out : Fin D.k) (o : Fin D.k→ℤ) (r : Fin D.q→Bool)
    (l u tail text : Word) :
    let q:=l++false::tail
    let h:=input D out
    travel D out (framed (files q text l.length) (loaded h o u) (flags (seen h o (u.length-1))) scan r)
      (framed (files q text (l.length+1)) (loaded h o u) (flags (seen h o u.length)) seek r) 1 := by
  let q:=l++false::tail
  let h:=input D out
  let B:=loaded h o u
  let m:=flags (seen h o (u.length-1))
  let ex:=files q text l.length
  let v:=scanned (joined ex B m)
  have hit : v src 0=false := (raw_here l tail false).1
  have f : command D out scan r v=some (event seek r v (external 2 1) idle (markOne h)) := by
    change (if v src 0 then _ else _)=_;rw [hit];rfl
  have S:=moved D out ex B m scan seek r r _ idle _ f
  have ext : change ex (external 2 1)=files q text (l.length+1) := by dsimp only [ex,files];rw [ex_move];simp [displacement]
  have flags1 : update B.head m (markOne h)=flags (seen h o u.length) := flagged ..
  simpa only [ext,still,flags1] using S

end Paper7.CircuitLanguages.Preparation.Scratch.Map
#print axioms Paper7.CircuitLanguages.Preparation.Scratch.Map.digit
