import Paper7.NativeDfsRingInverse
import Paper7.NativeHermiteRegisterOp

/-! A relative register address names a complete e-by-ell ring array.
Each instruction preserves the public multiplication table, the
source prefix and all ring registers other than its destination. -/
namespace Paper7.NativeDfsRing
open NativeBinary FinitePrecision WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
open PermissionJetProductCell PermissionJetRingRegisters Polynomial
open scoped Polynomial

def op {R:Type} [CommRing R] (e w ell:ℕ) (tag:Fin 16) (a b:R):R:=
  if tag=3 then inverseWord e w ell a else NativeHermiteMachine.operation tag a b
def save {R:Type} [CommRing R] (e w ell:ℕ) (r:Row) (s:ℕ→R) (j:ℕ):R:=if j=r.dst then op e w ell r.lut (s r.first) (s r.second) else s j
def place (width base i:ℕ):ℕ:=base+width*i
def placeT (width base i:Term k):Term k:=base.plus (width.times i)
def write (w ell e t base B:ℕ) (r:Row):List Row:=
  let S:=NativeJetStore.size w ell e;let a:=place S base r.first;let b:=place S base r.second;let d:=place S base r.dst;let c:=place S base B
  if r.lut=3 then invRows w ell e a t d c else if r.lut=0 then NativeJetStore.linear true w ell e a b d c
  else if r.lut=1 then NativeJetStore.linear false w ell e a b d c else NativeJetStore.product w ell e a b t d c
def writeT (w ell e t base B i j z:Term k) (tag:Fin 16):Family k:=
  let S:=NativeJetStore.sizeT w ell e;let a:=placeT S base i;let b:=placeT S base j;let d:=placeT S base z;let c:=placeT S base B
  if tag=3 then invT w ell e a t d c else if tag=0 then NativeJetStore.linearT true w ell e a b d c
  else if tag=1 then NativeJetStore.linearT false w ell e a b d c else NativeJetStore.productT w ell e a b t d c

theorem written (w ell e t base B i j z:Term k) (tag:Fin 16) (v:Fin k→ℕ):
    (writeT w ell e t base B i j z tag).rows v=write (w.eval v) (ell.eval v) (e.eval v) (t.eval v) (base.eval v)
      (B.eval v) ⟨i.eval v,j.eval v,z.eval v,tag⟩:=by
  unfold writeT write;dsimp only;split_ifs <;>simp only [inverse_rows,NativeJetStore.linear_rows,NativeJetStore.product_rows,
    placeT,place,NativeJetStore.sizeT,NativeJetStore.size,Term.plus,Term.eval,Bin.eval,Term.times_value]

def State (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (deg:f.natDegree=n+1) (w ell base B:ℕ)
    (m:ℤ→Bool) (s:ℕ→AlgebraWord f w ell):Prop:=∀i<B,rep f hm deg m (place (NativeJetStore.size w ell (n+1)) base i) (s i)

theorem inside (S b i B:ℕ) (h:i<B):place S b i+S≤place S b B:=by
  unfold place;rw [Nat.add_assoc];exact Nat.add_le_add_left (NativeHermiteMachine.before S i B h) b

theorem instruction (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (deg:f.natDegree=n+1)
    {w ell:ℕ} (t base B:ℕ) (r:Row) (s:ℕ→AlgebraWord f w ell) (m:ℤ→Bool)
    (tf:t+w*((n+1)*(n+1)*(n+1))≤base) (tab:tableHolds m (n+1) t (table (n:=n) f w)) (old:State f hm deg w ell base B m s)
    (x:r.first<B) (y:r.second<B) (z:r.dst<B):
    let out:=rows 0 m (write w ell (n+1) t base B r)
    (∀j:ℕ,j<base → out j=m j) ∧ State f hm deg w ell base B out (save (n+1) w ell r s):=by
  let e:=n+1;let S:=NativeJetStore.size w ell e;let a:=place S base r.first;let b:=place S base r.second
  let d:=place S base r.dst;let c:=place S base B;let out:=rows 0 m (write w ell e t base B r)
  have af:a+S≤c+1:=(inside S base _ B x).trans (Nat.le_succ _)
  have bf:b+S≤c+1:=(inside S base _ B y).trans (Nat.le_succ _)
  have df:d+S≤c+1:=(inside S base _ B z).trans (Nat.le_succ _)
  have lo:base≤c:=Nat.le_add_right ..;have ld:base≤d:=Nat.le_add_right ..
  have tableFit:t+w*(e*e*e)≤c+1:=tf.trans (lo.trans (Nat.le_succ _))
  have ax:=old r.first x;have by_:=old r.second y
  have action:(∀j:ℕ,j≤c→(j<d ∨ d+S≤j) → out j=m j) ∧ rep f hm deg out d (op e w ell r.lut (s r.first) (s r.second)):=by
    dsimp only [out,write,op,NativeHermiteMachine.operation]
    split
    · exact inverted f hm deg m a t d c _ af tableFit df ax tab
    · split
      · exact NativeJetStore.linear_value f hm deg true m a b d c _ _ af bf df ax by_
      · split
        · exact NativeJetStore.linear_value f hm deg false m a b d c _ _ af bf df ax by_
        · exact NativeJetStore.product_value f hm deg m a b t d c _ _ ⟨af,bf,tableFit⟩ df ax by_ tab
  refine ⟨fun j hj=>action.1 j (hj.le.trans lo) (Or.inl (hj.trans_le ld)),?_⟩
  intro i hi;by_cases same:i=r.dst
  · subst i;rw [save,if_pos rfl];exact action.2
  · rw [save,if_neg same]
    apply NativeJetStore.keep f hm deg (s i) action.1 ((inside S base i B hi).trans (Nat.le_succ _)) _ (old i hi)
    rcases lt_or_gt_of_ne same with lt|gt
    · exact Or.inl (inside S base i _ lt)
    · exact Or.inr (inside S base _ i gt)
end Paper7.NativeDfsRing
#print axioms Paper7.NativeDfsRing.instruction
