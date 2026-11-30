import Paper7.CircuitLanguageScratchBank

/-! A scratch-bank event has independently written data and visit
bits, with the two heads on each scratch pair moving together.
External inputs and outputs retain their own independent heads. -/
namespace Paper7.CircuitLanguages.Preparation.Scratch
open FiniteControl WordSimulation.MultiTape
variable {k p q : ℕ}
abbrev Glyph := Fin 2→Bool
abbrev Marks (k : ℕ) := Fin k→ℤ→Glyph

def flags (E : Extent k) : Marks k := fun i z _=>markBit (E.left i) (E.right i) z
def joined (ex : Store (Fin 2)) (b : Store (Fin k)) (m : Marks k) : Store (TapeId k) :=
  ⟨Sum.elim ex.head (Sum.elim b.head b.head),Sum.elim ex.tape (Sum.elim b.tape m)⟩
def dataBit (v : Bool) : Glyph := fun b=>if b=0 then v else true
def solid (v : Bool) : Glyph := fun _=>v

structure Changes (I : Type) where
  mov : I→Fin 3
  put : I→Option Glyph
def idle {I : Type} : Changes I := ⟨fun _=>1,fun _=>none⟩
def update {I : Type} (h : I→ℤ) (mem : I→ℤ→Glyph) (put : I→Option Glyph) :=
  fun i z b=>if z=h i then (put i).elim (mem i (h i) b) (fun x=>x b) else mem i z b
def change {I : Type} (s : Store I) (a : Changes I) : Store I :=
  ⟨fun i=>s.head i+displacement (a.mov i),update s.head s.tape a.put⟩
def event (pc : Fin (p+1)) (r : Fin q→Bool) (v : TapeId k→Glyph) (ex : Changes (Fin 2)) (w : Changes (Fin k))
    (marked : Fin k→Option Glyph) : FiniteControl.Event (TapeId k) p q :=
  let stores : TapeId k→Option Glyph:=Sum.elim ex.put (Sum.elim w.put marked)
  ⟨pc,r,fun i b=>(stores i).elim (v i b) (fun x=>x b),Sum.elim ex.mov (Sum.elim w.mov w.mov)⟩

theorem updated (pc : Fin (p+1)) (r : Fin q→Bool) (ex : Store (Fin 2)) (b : Store (Fin k)) (m : Marks k)
    (x : Changes (Fin 2)) (w : Changes (Fin k)) (marked : Fin k→Option Glyph) :
    operate (joined ex b m) (event pc r (scanned (joined ex b m)) x w marked)=
      ⟨pc,r,joined (change ex x) (change b w) (update b.head m marked)⟩ := by
  unfold operate event joined change update scanned
  congr 2
  · funext i;rcases i with i|i;exact rfl;rcases i with i|i <;>rfl
  · funext i z h;rcases i with i|i;exact rfl;rcases i with i|i <;>rfl

theorem kept {I : Type} (h : I→ℤ) (m : I→ℤ→Glyph) :
    update h m (fun _=>none)=m := by
  funext i z b
  by_cases eq:z=h i <;> simp [update,eq]

theorem still {I : Type} (s : Store I) : change s idle=s := by
  cases s with
  | mk h t=>simp [change,idle,displacement,kept]

theorem visit (b : Store (Fin k)) (E : Extent k)
    (near : ∀i,E.left i-1≤b.head i ∧ b.head i≤E.right i+1) :
    update b.head (flags E) (fun _=>some (solid true))=flags (expand E b.head) := by
  funext i z t
  exact mark_extend _ _ _ _ (near i).1 (near i).2

end Paper7.CircuitLanguages.Preparation.Scratch
#print axioms Paper7.CircuitLanguages.Preparation.Scratch.updated
