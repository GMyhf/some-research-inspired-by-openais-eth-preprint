import Paper7.AlgebraPermissionJetRingOne
import Paper7.AlgebraPermissionJetSeedRound

/-! The inverse input contains only the operand and the lower words
of the actual defining polynomial. The true companion recurrence
constructs every structure word before the seed is initialized. -/
namespace Paper7.PermissionJetInverseSource
open NativeBinary WordSimulation.MultiTape Interpreter Flat FinitePrecision PermissionJetRingRegisters
  PermissionJetProductCell PermissionJetSeedRound PermissionCoordinateInput PermissionCompanionPolynomial Polynomial
open scoped Polynomial
def tableBase (w ell e:ℕ):=size w ell e
def zeroBase (w ell e:ℕ):=tableBase w ell e+w*(e*e*e)
def unitBase (w ell e:ℕ):=zeroBase w ell e+w
def file {n w:ℕ} (ell:ℕ) (x:ℕ→ℕ→Word w) (c:Fin (n+1)→Word w):List Bool:=
  xBlock w ell (n+1) x++words w (n+1) (fun i=>if h:i<n+1 then c ⟨i,h⟩ else 0)
theorem raw {w n:ℕ} (ell:ℕ) (x:ℕ→ℕ→Word w) (c:Fin (n+1)→Word w):
    let e:=n+1;let xs:=file ell x c;let m:=memory xs
    xs.length=w*(ell*e+e) ∧ holds m ell e 0 x ∧
    ∀i:Fin e,view m (tableBase w ell e+w*i.val) w=encode w (c i):=by
  let e:=n+1;let X:=xBlock w ell e x;let f(i:ℕ):Word w:=if h:i<e then c ⟨i,h⟩ else 0
  let C:=words w e f;let m:=memory (X++C)
  have l:X.length=ell*e*w:=bytes ..;have l':C.length=e*w:=bytes ..
  obtain ⟨hx,hc⟩:=view_split m 0 X C (memory_view _)
  dsimp only;refine ⟨?_,?_,?_⟩
  · change (X++C).length=_;rw [List.length_append,l,l'];ring
  · intro r k hr hk
    have see:=field w _ 0 (r*e+k) (fun t=>x (t/e) (t%e)) m (PermissionCoordinateGrid.address_lt _ _ _ _ hr hk) hx
    dsimp only at see;rw [(digits r k e hk).1,(digits r k e hk).2] at see;exact see
  · intro i;have see:=field w _ (0+X.length) i f m i.isLt hc
    rw [show f i=c i by dsimp only [f];rw [dif_pos (show i.val<e from i.isLt)],Nat.zero_add,l] at see
    simpa only [tableBase,size,Nat.mul_comm (ell*e) w] using see

def prepare (w ell n:ℕ):List Row:=
  let e:=n+1;let t:=tableBase w ell e;let z:=zeroBase w ell e
  PermissionCompanionTable.tableRows w n t z++PermissionJetSeedFile.full w (ell*e) z (unitBase w ell e)

variable (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
theorem prepared {w ell:ℕ} (x:AlgebraWord f w ell):
    let e:=n+1;let t:=tableBase w ell e;let d:=unitBase w ell e
    let xs:=file ell (array f hm degree x) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
    let out:=rows 0 (memory xs) (prepare w ell n)
    xs.length=w*(ell*e+e) ∧ rep f hm degree out 0 x ∧ rep f hm degree out d (1:AlgebraWord f w ell) ∧
      tableHolds out e t (table (n:=n) f w):=by
  let e:=n+1;let t:=tableBase w ell e;let z:=zeroBase w ell e;let d:=unitBase w ell e
  let c:=TruncatedProbeMenu.reduce w∘coeffs (n:=n) f;let X:=array f hm degree x;let xs:=file ell X c
  let m:=memory xs;let m1:=rows 0 m (PermissionCompanionTable.tableRows w n t z)
  have order:e≤e*e*e:=by
    have lo:1≤e:=by omega
    have mid:e≤e*e:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left e lo
    have top:e*e≤e*e*e:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (e*e) lo
    exact mid.trans top
  obtain ⟨len,ax,coeffs_⟩:=raw ell X c
  obtain ⟨keepT,vals⟩:=PermissionCompanionTable.produced t z c m (Nat.add_le_add_left (Nat.mul_le_mul_left w order) t) le_rfl coeffs_
  have x':rep f hm degree m1 0 x:=unchanged f hm degree x keepT (by simp only [Nat.zero_add];rfl) ax
  have rawTable:tableHolds m1 e t (table (n:=n) f w):=by
    intro i j k hi hj hk
    change k<n+1 at hk
    simpa only [PermissionJetRingRegisters.table,PermissionCompanionSource.matrix,dif_pos hk,coeffAt,c] using vals ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩
  obtain ⟨kept,unit⟩:=PermissionJetRingOne.initialized f hm degree w ell z d m1 le_rfl
  have end_:0+size w ell e≤z:=by rw [Nat.zero_add];exact Nat.le_add_right _ _
  dsimp only;simp only [prepare,rows_append]
  exact ⟨len,unchanged f hm degree x kept end_ x',unit,table_keep _ m1 _ kept le_rfl rawTable⟩
#print axioms raw
#print axioms prepared
end Paper7.PermissionJetInverseSource
