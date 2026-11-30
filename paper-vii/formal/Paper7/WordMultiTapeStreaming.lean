import Paper7.WordMultiTapeOpcodePasses

/-! A generic physical realization of finite-control, two-input streaming
transducers with a third append-only output tape. Both input heads may
move by one cell per step. The emitted alphabet is written on real tracks. -/
namespace Paper7.WordSimulation.MultiTape.Streaming
open Interpreter

structure Alphabet (X : Type) (b : ℕ) where
  put : X→Fin b→Bool
  get : (Fin b→Bool)→X
  exact (x : X) : get (put x)=x

structure Rule (Q Z : Type) where
  mode : Q
  left : Fin 3
  right : Fin 3
  put : Option Z

structure State (Q Z : Type) where
  mode : Q
  left : ℤ
  right : ℤ
  out : List Z

def sym (blank : Z) (xs : List Z) (p : ℤ) : Z :=
  if p<0 then blank else xs[p.toNat]?.getD blank

theorem sym_snoc (blank : Z) (xs : List Z) (z : Z) (p : ℤ) :
    sym blank (xs++[z]) p=if p=(xs.length:ℤ) then z else sym blank xs p := by
  by_cases h : p<0
  · have ne : p≠(xs.length:ℤ):=by omega
    simp [sym,h,ne]
  · by_cases e : p=(xs.length:ℤ)
    · subst p;simp [sym]
    · by_cases lo : p.toNat<xs.length
      · simp [sym,h,e,List.getElem?_append_left lo]
      · have hi : (xs++[z]).length≤p.toNat:=by simp;omega
        simp [sym,h,e,List.getElem?_eq_none hi,List.getElem?_eq_none (by omega : xs.length≤p.toNat)]

structure Schema (Q X Y Z : Type) (q b : ℕ) where
  register : Alphabet Q q
  first : Alphabet X b
  second : Alphabet Y b
  result : Z→Fin b→Bool
  blank : Z
  transition : Q→X→Y→Rule Q Z

variable (S : Schema Q X Y Z q b)

def config (f : ℤ→X) (g : ℤ→Y) (t : State Q Z) : Config q 3 b :=
  ⟨S.register.put t.mode,pick t.left t.right t.out.length,fun i z=>pick (S.first.put (f z)) (S.second.put (g z))
    (S.result (sym S.blank t.out z)) i⟩

def next (t : State Q Z) (a : X) (b_ : Y) : State Q Z :=
  let r:=S.transition t.mode a b_
  ⟨r.mode,t.left+displacement r.left,t.right+displacement r.right,t.out++r.put.toList⟩

def readRule (v : Query q 3 b→Bool) :=
  S.transition (S.register.get (v ∘ Sum.inl)) (S.first.get (fun j=>v (.inr (0,j)))) (S.second.get (fun j=>v (.inr (1,j))))

def command (v : Query q 3 b→Bool) : Action q 3 b :=
  let r:=readRule S v
  ⟨S.register.put r.mode,fun i=>pick (fun j=>v (.inr (0,j))) (fun j=>v (.inr (1,j)))
    (r.put.elim (fun j=>v (.inr (2,j))) S.result) i,pick r.left r.right (if r.put.isSome then 2 else 1)⟩

def machine : Machine q 3 b := ⟨Vector.ofFn (fun i=>some (command S (decodeKey i)))⟩

theorem fetched (f : ℤ→X) (g : ℤ→Y) (t : State Q Z) :
    readRule S (read (config S f g t))=S.transition t.mode (f t.left) (g t.right) := by
  change S.transition (S.register.get (S.register.put t.mode)) (S.first.get (S.first.put (f t.left)))
    (S.second.get (S.second.put (g t.right)))=_
  rw [S.register.exact,S.first.exact,S.second.exact]

theorem one (f : ℤ→X) (g : ℤ→Y) (t : State Q Z) :
    step (machine S) (config S f g t)=config S f g (next S t (f t.left) (g t.right)) := by
  let C:=config S f g t
  let r:=S.transition t.mode (f t.left) (g t.right)
  have table : (machine S).table[code (read C)]=some (command S (read C)) := by
    change (Vector.ofFn _)[(code (read C)).val]=_
    rw [Vector.getElem_ofFn,decode_code]
  change applyAction (((machine S).table[code (read C)]).getD _) C=_
  rw [table]
  simp only [Option.getD_some,command,show readRule S (read C)=r from fetched ..]
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i
    fin_cases i
    · rfl
    · rfl
    · change (t.out.length:ℤ)+displacement (if r.put.isSome then 2 else 1)=((t.out++r.put.toList).length:ℤ)
      cases h : r.put <;> simp [displacement]
  · funext i z j
    fin_cases i
    · change (if z=t.left then S.first.put (f t.left) j else S.first.put (f z) j)=S.first.put (f z) j
      by_cases e : z=t.left <;> simp [e]
    · change (if z=t.right then S.second.put (g t.right) j else S.second.put (g z) j)=S.second.put (g z) j
      by_cases e : z=t.right <;> simp [e]
    · change (if z=(t.out.length:ℤ) then r.put.elim (S.result (sym S.blank t.out t.out.length)) S.result j else S.result (sym S.blank t.out z) j)=
        S.result (sym S.blank (t.out++r.put.toList) z) j
      cases r.put <;> by_cases e : z=(t.out.length:ℤ) <;> simp [e,sym_snoc]

def Runs (f : ℤ→X) (g : ℤ→Y) (u : State Q Z) (n : ℕ) (v : State Q Z) :=
  run (machine S) (config S f g u) n=config S f g v

theorem Runs.chain {f : ℤ→X} {g : ℤ→Y} {s t u : State Q Z} {n m : ℕ} (a : Runs S f g s n t) (b : Runs S f g t m u) :
    Runs S f g s (n+m) u := by unfold Runs at *;rw [RecordSource.Printer.run_add,a,b]

theorem single (f : ℤ→X) (g : ℤ→Y) (s : State Q Z) : Runs S f g s 1 (next S s (f s.left) (g s.right)):=one ..

end Paper7.WordSimulation.MultiTape.Streaming
#print axioms Paper7.WordSimulation.MultiTape.Streaming.one
