import Paper7.WordMultiTapeFormulaFresh
import Paper7.WordMultiTapeExecution

/-! Contiguous fresh rows for a complete machine tableau. Original
bits occupy the first interval. Each subsequent time slice contains
all registers, tape-head indicators and data, followed by the actual
finite control response. -/
namespace Paper7.WordSimulation.MultiTape.UniformTableau
open CounterCode.Stmt.Emitter

abbrev Lane (k B : ℕ):=Fin k ⊕ (Fin k×Fin B)
abbrev Col (q k B W : ℕ):=Fin q ⊕ (Lane k B×Fin W)
abbrev Slots (q k B W : ℕ):=Col q k B W ⊕ Answer q k B
def laneCode (k B : ℕ) : Lane k B≃Fin (k+k*B):=((Equiv.refl _).sumCongr finProdFinEquiv).trans finSumFinEquiv
def colCode (q k B W : ℕ) : Col q k B W≃Fin (q+(k+k*B)*W):=
  ((Equiv.refl _).sumCongr (((laneCode k B).prodCongr (Equiv.refl _)).trans finProdFinEquiv)).trans finSumFinEquiv
def count (q k B W : ℕ):=q+(k+k*B)*W
def stride (q k B W : ℕ):=count q k B W+(q+k*B+k*3)
def slotCode (q k B W : ℕ) : Slots q k B W≃Fin (stride q k B W):=
  ((colCode q k B W).sumCongr (answerCode q k B)).trans finSumFinEquiv

def address (n t : ℕ) (c : Slots q k B W):=n+t*stride q k B W+(slotCode q k B W c).val
def rowBase (n t : ℕ) (q k B W : ℕ):=n+t*stride q k B W
def key (n : ℕ) : Fin n ⊕ (ℕ×Slots q k B W)→ℤ
  | .inl i=>(i.val:ℤ) | .inr (t,c)=>(address n t c:ℕ)

theorem offset_inj (p r : ℕ) (i j : Fin D) (eq : p*D+i.val=r*D+j.val) : p=r ∧ i=j:=by
  have hb:=i.isLt;have jb:=j.isLt
  have e : p=r:=by
    rcases lt_trichotomy p r with less|h|more
    · have :=Nat.mul_le_mul_right D (show p+1≤r from less)
      rw [Nat.succ_mul] at this;omega
    · exact h
    · have :=Nat.mul_le_mul_right D (show r+1≤p from more)
      rw [Nat.succ_mul] at this;omega
  refine ⟨e,Fin.ext ?_⟩;subst r;omega

theorem key_inj (n q k B W : ℕ) : Function.Injective (key (q:=q) (k:=k) (B:=B) (W:=W) n):=by
  intro x y eq
  rcases x with i|⟨t,c⟩ <;> rcases y with j|⟨u,b⟩
  · have h : (i.val:ℤ)=(j.val:ℤ):=eq
    exact congrArg Sum.inl (Fin.ext (by exact_mod_cast h))
  · change (i.val:ℤ)=((address n u b:ℕ):ℤ) at eq;have:=i.isLt;unfold address at eq;omega
  · change ((address n t c:ℕ):ℤ)=(j.val:ℤ) at eq;have:=j.isLt;unfold address at eq;omega
  · change ((address n t c:ℕ):ℤ)=((address n u b:ℕ):ℤ) at eq
    have equal : address n t c=address n u b:=by exact_mod_cast eq
    have h:=offset_inj t u (slotCode q k B W c) (slotCode q k B W b) (by unfold address at equal;omega)
    obtain ⟨rfl,slots⟩:=h;have typed: c=b:=(slotCode q k B W).injective slots;subst b;rfl

def pin (o : ℤ) (C : Config q k B) : Col q k B W→Bool
  | .inl i=>C.register i
  | .inr (.inl j,i)=>decide (C.head j=position o i)
  | .inr (.inr (j,b),i)=>C.tape j (position o i) b

def reference (M : Machine q k B) (S : Config q k B) (o : ℤ) (x : Fin n→Bool) :
    Fin n ⊕ (ℕ×Slots q k B W)→Bool
  | .inl i=>x i
  | .inr (t,.inl c)=>pin o (MultiTape.run M S t) c
  | .inr (t,.inr a)=>actionBits (result M (code (read (MultiTape.run M S t)))) a

noncomputable def model (M : Machine q k B) (S : Config q k B) (o : ℤ) (x : Fin n→Bool) (W : ℕ) : ℤ→Bool:=
  Function.extend (key (q:=q) (k:=k) (B:=B) (W:=W) n) (reference M S o x) (fun _=>false)

theorem indexed (M : Machine q k B) (S : Config q k B) (o : ℤ) (x : Fin n→Bool) (W : ℕ) (j : Fin n ⊕ (ℕ×Slots q k B W)):
    model M S o x W (key n j)=reference M S o x j:=(key_inj n q k B W).extend_apply _ _ _

def cellCount (q k B : ℕ) (W : Term d):=(Term.constant q).plus ((Term.constant (k+k*B)).times W)
def rowSize (q k B : ℕ) (W : Term d):=(cellCount q k B W).plus (.constant (q+k*B+k*3))
def baseTerm (q k B : ℕ) (n t W : Term d):=n.plus (t.times (rowSize q k B W))
def regTerm (base : Term d) (i : Fin q):=base.plus (.constant i.val)
def laneTerm (q : ℕ) (base W : Term d) (l : Lane k B) (i : Term d):=
  base.plus ((Term.constant q).plus (i.plus (W.times (.constant (laneCode k B l).val))))
def actionTerm (base W : Term d) (a : Answer q k B):=base.plus ((cellCount q k B W).plus (.constant (answerCode q k B a).val))

theorem cell_count (q k B : ℕ) (W : Term d) (v : Fin d→ℕ) : (cellCount q k B W).eval v=count q k B (W.eval v):=by
  simp [cellCount,count,Term.plus,Term.eval,Bin.eval,Term.times_value]
theorem row_size (q k B : ℕ) (W : Term d) (v : Fin d→ℕ) : (rowSize q k B W).eval v=stride q k B (W.eval v):=by
  simp only [rowSize,Term.plus,Term.eval,Bin.eval,cell_count,stride]
theorem base_value (q k B : ℕ) (n t W : Term d) (v : Fin d→ℕ) :
    (baseTerm q k B n t W).eval v=rowBase (n.eval v) (t.eval v) q k B (W.eval v):=by
  simp only [baseTerm,Term.plus,Term.eval,Bin.eval,Term.times_value,row_size,rowBase]

end Paper7.WordSimulation.MultiTape.UniformTableau
#print axioms Paper7.WordSimulation.MultiTape.UniformTableau.indexed
