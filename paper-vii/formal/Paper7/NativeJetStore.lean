import Paper7.NativeBinaryCopy
import Paper7.NativeBinarySubview
import Paper7.AlgebraPermissionJetRingRegisters
import Paper7.AlgebraPermissionJetProductPrint
import Paper7.AlgebraPermissionJetLinearPrint

/-! Actual complete coordinate arrays can be written back to a named
register bank. Every earlier cell outside that bank is preserved. -/
namespace Paper7.NativeJetStore
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial

def size (w ell e : ℕ):ℕ:=w*(ell*e)
def sizeT (w ell e : Term k):Term k:=w.times (ell.times e)

theorem copied (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell:ℕ} (m : ℤ→Bool) (a d : ℕ) (x:AlgebraWord f w ell)
    (disj:a+size w ell (n+1)≤d ∨ d+size w ell (n+1)≤a)
    (ax:rep f hm degree m a x):
    rep f hm degree (rows 0 m (copyRows (size w ell (n+1)) a d)) d x:=by
  have all_:=copy_value (size w ell (n+1)) a d m disj
  intro r i hr hi
  have room:w*(r*(n+1)+i)+w≤size w ell (n+1):=by
    simpa only [Nat.zero_add] using after w 0 _ _ (PermissionCoordinateGrid.address_lt _ _ _ _ hr hi)
  exact (subview _ m d a _ all_ _ w room).trans (ax r i hr hi)

def product (w ell e a b t d cap : ℕ):List Row:=
  PermissionJetProductFile.full w ell e a b t (cap+1)++
    copyRows (size w ell e) (cap+1) d
def linear (add : Bool) (w ell e a b d cap : ℕ):List Row:=
  PermissionJetLinearCells.full add w (ell*e) a b (cap+1)++
    copyRows (size w ell e) (cap+1) d

theorem product_value (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell:ℕ} (m : ℤ→Bool) (a b t d cap:ℕ) (x y:AlgebraWord f w ell)
    (fit:fits w ell (n+1) a b t (cap+1)) (dest:d+size w ell (n+1)≤cap+1)
    (ax:rep f hm degree m a x) (by_:rep f hm degree m b y)
    (tc:tableHolds m (n+1) t (table (n:=n) f w)):
    let out:=rows 0 m (product w ell (n+1) a b t d cap)
    (∀j:ℕ,j≤cap → (j<d ∨ d+size w ell (n+1)≤j) → out j=m j) ∧
      rep f hm degree out d (x*y):=by
  have first:=multiply f hm degree m a b t (cap+1) x y fit ax by_ tc
  dsimp only;simp only [product,rows_append]
  refine ⟨?_,copied f hm degree _ (cap+1) d (x*y) (Or.inr dest) first.2⟩
  intro j hj away
  exact (copy_other _ _ _ j _ away).trans (first.1 j (by omega))

theorem linear_value (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell:ℕ} (add : Bool) (m : ℤ→Bool) (a b d cap:ℕ) (x y:AlgebraWord f w ell)
    (ha:a+size w ell (n+1)≤cap+1) (hb:b+size w ell (n+1)≤cap+1)
    (dest:d+size w ell (n+1)≤cap+1)
    (ax:rep f hm degree m a x) (by_:rep f hm degree m b y):
    let out:=rows 0 m (linear add w ell (n+1) a b d cap)
    (∀j:ℕ,j≤cap → (j<d ∨ d+size w ell (n+1)≤j) → out j=m j) ∧
      rep f hm degree out d (act add x y):=by
  have first:=PermissionJetRingRegisters.linear f hm degree add m a b (cap+1) x y ha hb ax by_
  dsimp only;simp only [linear,rows_append]
  refine ⟨?_,copied f hm degree _ (cap+1) d (act add x y) (Or.inr dest) first.2⟩
  intro j hj away
  exact (copy_other _ _ _ j _ away).trans (first.1 j (by omega))

def productT (w ell e a b t d cap:Term k):Family k:=
  .seq (PermissionJetProductPrint.fullT w ell e a b t (cap.plus (.constant 1)))
    (copyTemplate (sizeT w ell e) (cap.plus (.constant 1)) d)
def linearT (add:Bool) (w ell e a b d cap:Term k):Family k:=
  .seq (PermissionJetLinearPrint.fullT add w (ell.times e) a b (cap.plus (.constant 1)))
    (copyTemplate (sizeT w ell e) (cap.plus (.constant 1)) d)

theorem product_rows (w ell e a b t d cap:Term k) (v:Fin k→ℕ):
    (productT w ell e a b t d cap).rows v=
      product (w.eval v) (ell.eval v) (e.eval v) (a.eval v) (b.eval v) (t.eval v) (d.eval v) (cap.eval v):=by
  simp only [productT,Family.rows,PermissionJetProductPrint.printed,copy_template,sizeT,Term.times_value,
    Term.plus,Term.eval,Bin.eval,product,size]
theorem linear_rows (add:Bool) (w ell e a b d cap:Term k) (v:Fin k→ℕ):
    (linearT add w ell e a b d cap).rows v=
      linear add (w.eval v) (ell.eval v) (e.eval v) (a.eval v) (b.eval v) (d.eval v) (cap.eval v):=by
  simp only [linearT,Family.rows,PermissionJetLinearPrint.printed,copy_template,sizeT,Term.times_value,
    Term.plus,Term.eval,Bin.eval,linear,size]

#print axioms product_value
#print axioms linear_value
end Paper7.NativeJetStore
