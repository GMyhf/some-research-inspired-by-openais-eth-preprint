import Paper7.WordMultiTapeCounterCompact
import Paper7.WordMultiTapeCounterBounds

/-! A reusable finite output program operates on unary coordinate
heads and a statically allocated scratch interval. Its certificate
uses actual counter statements and a polynomial time expression. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter

inductive Fee where
  | fixed (n : ℕ) | input | add (a b : Fee) | mul (a b : Fee)

def Fee.eval : Fee→ℕ→ℕ
  | .fixed n,_=>n | .input,n=>n | .add a b,n=>a.eval n+b.eval n | .mul a b,n=>a.eval n*b.eval n

theorem Fee.polynomial (f : Fee) : ∃C d : ℕ,∀n,f.eval n≤C*(n+1)^d:=by
  induction f with
  | fixed c=>exact ⟨c,0,by simp [Fee.eval]⟩
  | input=>exact ⟨1,1,by simp [Fee.eval]⟩
  | add f g hf hg=>
    obtain ⟨A,d,h⟩:=hf;obtain ⟨B,e,k⟩:=hg
    refine ⟨A+B,d+e,fun n=>?_⟩
    have p : (n+1)^d≤(n+1)^(d+e):=Nat.pow_le_pow_right (by omega) (by omega)
    have q : (n+1)^e≤(n+1)^(d+e):=Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.add_mul]
    exact Nat.add_le_add ((h n).trans (Nat.mul_le_mul_left _ p)) ((k n).trans (Nat.mul_le_mul_left _ q))
  | mul f g hf hg=>
    obtain ⟨A,d,h⟩:=hf;obtain ⟨B,e,k⟩:=hg
    refine ⟨A*B,d+e,fun n=>?_⟩
    rw [Nat.pow_add];exact (Nat.mul_le_mul (h n) (k n)).trans (le_of_eq (by ac_rfl))

structure Space (K d : ℕ) where
  first : ℕ
  fits : first+d≤K

def Space.slot (w : Space K d) (i : Fin d) : Fin K:=⟨w.first+i.val,by have:=w.fits;have:=i.isLt;omega⟩
def Space.trim (w : Space K d) (small : e≤d) : Space K e:=⟨w.first,by have:=w.fits;omega⟩
def Space.later (w : Space K d) (offset e : ℕ) (small : offset+e≤d) : Space K e:=⟨w.first+offset,by have:=w.fits;omega⟩

def Before (p : Fin k→Fin K) (w : Space K d):=∀i,(p i).val<w.first
def Clear (s : Store Z K) (w : Space K d):=∀i,s.reg (w.slot i)=0
def Limited (s : Store Z K) (p : Fin k→Fin K) (n : ℕ):=∀i,s.reg (p i)≤n
def write (s : Store Z K) (xs : List Z) : Store Z K:={s with out:=s.out++xs}

theorem Clear.trim {s : Store Z K} {w : Space K d} (h : Clear s w) (small : e≤d) : Clear s (w.trim small):=
  fun i=>h ⟨i.val,i.isLt.trans_le small⟩

theorem Below {w : Space K d} {p : Fin k→Fin K} (h : Before p w) (i : Fin k) (j : Fin d) : p i≠w.slot j:=by
  intro bad;have q:=congrArg Fin.val bad;change (p i).val=w.first+j.val at q;have:=h i;omega

theorem Space.injective (w : Space K d) : Function.Injective w.slot:=by
  intro i j eq;apply Fin.ext;have v:=congrArg Fin.val eq;change w.first+i.val=w.first+j.val at v;omega

theorem stored (s : Store Z K) (a b : List Z) : write (write s a) b=write s (a++b):=by simp [write,List.append_assoc]

structure Printer (Z : Type) (k : ℕ) where
  scratch : ℕ
  fee : Fee
  text : (Fin k→ℕ)→List Z
  stmt {K : ℕ} (p : Fin k→Fin K) (w : Space K scratch) : Stmt Z K
  run {K : ℕ} (p : Fin k→Fin K) (w : Space K scratch) (s : Store Z K) (n : ℕ) (outside : Before p w)
    (clean : Clear s w) (limit : Limited s p n) :
    ∃t,t≤fee.eval n ∧ Does (stmt p w) s t (write s (text (s.reg ∘ p)))

def empty : Printer Z k where
  scratch:=0;fee:=.fixed 1;text:=fun _=>[];stmt:=fun _ _=>.skip
  run:=fun _ _ s _ _ _ _=>⟨1,le_rfl,by simp only [write,List.append_nil];exact Does.skip s⟩

def letter (z : Z) : Printer Z k where
  scratch:=0;fee:=.fixed 1;text:=fun _=>[z];stmt:=fun _ _=>.emit z
  run:=fun _ _ s _ _ _ _=>⟨1,le_rfl,Does.emit s z⟩

def append (a b : Printer Z k) : Printer Z k where
  scratch:=max a.scratch b.scratch;fee:=.add a.fee b.fee;text:=fun v=>a.text v++b.text v
  stmt:=fun p w=>.seq (a.stmt p (w.trim (Nat.le_max_left ..))) (b.stmt p (w.trim (Nat.le_max_right ..)))
  run:=by
    intro K p w s n outer clean limit
    obtain ⟨u,hu,h⟩:=a.run p _ s n outer (clean.trim (Nat.le_max_left ..)) limit
    obtain ⟨v,hv,t⟩:=b.run p _ (write s (a.text (s.reg ∘ p))) n outer (clean.trim (Nat.le_max_right ..)) limit
    exact ⟨u+v,Nat.add_le_add hu hv,by rw [←stored];exact Does.seq h t⟩

def text (xs : List Z) : Printer Z k:=xs.foldr (fun z p=>append (letter z) p) empty

theorem text_value (xs : List Z) (v : Fin k→ℕ) : (text xs).text v=xs:=by
  induction xs with | nil=>rfl | cons z xs ih=>change z::(text xs).text v=z::xs;rw [ih]

def copies (i : Fin k) (z : Z) : Printer Z k where
  scratch:=2;fee:=.add (.mul (.fixed 10) .input) (.fixed 3);text:=fun v=>List.replicate (v i) z
  stmt:=fun p w=>emitKept (p i) (w.slot 0) (w.slot 1) z
  run:=by
    intro K p w s n outer clean limit
    have ne : w.slot 0≠w.slot 1:=fun bad=>absurd (w.injective bad) (by decide)
    have real:=kept s (p i) (w.slot 0) (w.slot 1) z (Below outer i 0) (Below outer i 1) ne (clean 0) (clean 1)
    exact ⟨_,Nat.add_le_add_right (Nat.mul_le_mul_left 10 (limit i)) 3,real⟩

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.copies
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.Fee.polynomial
