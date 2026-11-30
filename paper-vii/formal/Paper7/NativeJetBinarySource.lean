import Paper7.NativeJetBinaryLoop
import Paper7.NativeBinaryPrefixMemory
import Paper7.AlgebraPermissionJetInverseSource

/-! A binary exponent precedes the original operand and the true monic
polynomial coefficients. The constructor generates its multiplication
table and unit internally while preserving every exponent bit. -/
namespace Paper7.NativeJetBinaryPower
open NativeBinary WordSimulation.MultiTape Interpreter Flat FinitePrecision PermissionJetRingRegisters
  PermissionJetProductCell PermissionCoordinateInput PermissionCompanionPolynomial Polynomial
open scoped Polynomial

def tableBase (w ell e h : ℕ):=h+size w ell e
def zeroBase (w ell e h : ℕ):=tableBase w ell e h+w*(e*e*e)
def unitBase (w ell e h : ℕ):=zeroBase w ell e h+w
def sourceFile {n w : ℕ} (ell : ℕ) (x : ℕ→ℕ→Word w) (c : Fin (n+1)→Word w) (bs : List Bool):=
  bs++PermissionJetInverseSource.file ell x c

def prepare (w ell n h : ℕ):List Row:=
  let e:=n+1;let t:=tableBase w ell e h;let z:=zeroBase w ell e h
  PermissionCompanionTable.tableRows w n t z++PermissionJetSeedFile.full w (ell*e) z (unitBase w ell e h)

theorem raw {w n : ℕ} (ell : ℕ) (x : ℕ→ℕ→Word w) (c : Fin (n+1)→Word w) (bs : List Bool):
    let e:=n+1;let xs:=sourceFile ell x c bs;let m:=memory xs
    xs.length=bs.length+w*(ell*e+e) ∧ holds m ell e bs.length x ∧
      ∀i:Fin e,view m (tableBase w ell e bs.length+w*i.val) w=encode w (c i):=by
  obtain ⟨len,ax,coeff⟩:=PermissionJetInverseSource.raw ell x c
  dsimp only
  refine ⟨by rw [sourceFile,List.length_append,len],?_,?_⟩
  · intro r i hr hi
    have shifted:=suffix_view bs (PermissionJetInverseSource.file ell x c) (slot w 0 (n+1) r i) w
    simp only [slot,Nat.zero_add] at shifted
    have original:=ax r i hr hi
    simp only [slot,Nat.zero_add] at original
    exact shifted.trans original
  · intro i
    have shifted:=suffix_view bs (PermissionJetInverseSource.file ell x c)
      (PermissionJetInverseSource.tableBase w ell (n+1)+w*i.val) w
    simpa only [tableBase,size,PermissionJetInverseSource.tableBase,PermissionJetSeedRound.size,Nat.add_assoc]
      using shifted.trans (coeff i)

theorem prepared (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell:ℕ} (x:AlgebraWord f w ell) (bs : List Bool):
    let e:=n+1;let h:=bs.length;let t:=tableBase w ell e h;let d:=unitBase w ell e h
    let xs:=sourceFile ell (array f hm degree x) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) bs
    let out:=rows 0 (memory xs) (prepare w ell n h)
    (∀j:ℕ,j<h → out j=memory xs j) ∧ rep f hm degree out h x ∧
      rep f hm degree out d (1:AlgebraWord f w ell) ∧ tableHolds out e t (table (n:=n) f w):=by
  let e:=n+1;let h:=bs.length;let t:=tableBase w ell e h;let z:=zeroBase w ell e h;let d:=unitBase w ell e h
  let c:=TruncatedProbeMenu.reduce w∘coeffs (n:=n) f
  let xs:=sourceFile ell (array f hm degree x) c bs
  let m:=memory xs;let mid:=rows 0 m (PermissionCompanionTable.tableRows w n t z)
  have order:e≤e*e*e:=by
    have lo:1≤e:=by omega
    have a:e≤e*e:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left e lo
    have b:e*e≤e*e*e:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (e*e) lo
    exact a.trans b
  obtain ⟨_,ax,coeff⟩:=raw ell (array f hm degree x) c bs
  obtain ⟨old,vals⟩:=PermissionCompanionTable.produced t z c m
    (Nat.add_le_add_left (Nat.mul_le_mul_left w order) t) le_rfl coeff
  have orig:rep f hm degree mid h x:=unchanged f hm degree x old le_rfl ax
  have live:tableHolds mid e t (table (n:=n) f w):=by
    intro i j k hi hj hk
    change k<n+1 at hk
    simpa only [PermissionJetRingRegisters.table,PermissionCompanionSource.matrix,dif_pos hk,coeffAt,c]
      using vals ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩
  obtain ⟨kept,unit⟩:=PermissionJetRingOne.initialized f hm degree w ell z d mid le_rfl
  have tz:t≤z:=Nat.le_add_right _ _
  have ht:h≤t:=Nat.le_add_right _ _
  dsimp only;simp only [prepare,rows_append]
  exact ⟨fun j hj=>(kept j ((hj.trans_le ht).trans_le tz)).trans (old j (hj.trans_le ht)),
    unchanged f hm degree x kept tz orig,unit,table_keep _ mid _ kept le_rfl live⟩

#print axioms prepared
end Paper7.NativeJetBinaryPower
