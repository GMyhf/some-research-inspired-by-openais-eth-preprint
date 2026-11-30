import Paper7.AlgebraPermissionCompanionTable
import Paper7.AlgebraPermissionCoordinateMachine

/-! The original input file contains both jet operands and only the
coefficients below the leading monic term. The physical constructor
takes its multiplication constants from the resulting companion cells. -/
namespace Paper7.PermissionCompanionSource
open NativeBinary WordSimulation.MultiTape Interpreter Flat FinitePrecision PermissionCoordinateGrid
  PermissionCoordinateInput PermissionCoordinateBlocks PermissionCoordinateSweep PermissionCoordinateMachine
open scoped BigOperators
def start (w ell e:ℕ):=w*(2*(ell*e))
def file {n w:ℕ} (ell:ℕ) (x y:ℕ→ℕ→Word w) (c:Fin (n+1)→Word w):List Bool:=
  xBlock w ell (n+1) x++(xBlock w ell (n+1) y++words w (n+1) (fun i=>if h:i<n+1 then c ⟨i,h⟩ else 0))

def matrix {n w:ℕ} (c:Fin (n+1)→Word w) (i j k:ℕ):Word w:=
  if h:k<n+1 then PermissionCompanion.power c (i+j) ⟨k,h⟩ else 0

theorem raw {n w:ℕ} (ell:ℕ) (x y:ℕ→ℕ→Word w) (c:Fin (n+1)→Word w):
    let e:=n+1;let xs:=file ell x y c;let m:=memory xs
    xs.length=w*(2*(ell*e)+e) ∧
    (∀r i,r<ell → i<e → view m (xAddr w e r i) w=encode w (x r i)) ∧
    (∀r j,r<ell → j<e → view m (yAddr w ell e r j) w=encode w (y r j)) ∧
      ∀i:Fin e,view m (start w ell e+w*i.val) w=encode w (c i):=by
  let e:=n+1;let xs:=file ell x y c;let m:=memory xs
  let X:=xBlock w ell e x;let Y:=xBlock w ell e y
  let f(i:ℕ):Word w:=if h:i<e then c ⟨i,h⟩ else 0
  let C:=words w e f
  have lx:X.length=ell*e*w:=bytes ..;have ly:Y.length=ell*e*w:=bytes ..
  have lc:C.length=e*w:=bytes ..
  have h:view m 0 (X++(Y++C)).length=X++(Y++C):=memory_view _
  obtain ⟨hx,hyc⟩:=view_split m 0 X (Y++C) h
  obtain ⟨hy,hc⟩:=view_split m (0+X.length) Y C hyc
  dsimp only;constructor
  · change (X++(Y++C)).length=w*(2*(ell*e)+e)
    rw [List.length_append,List.length_append,lx,ly,lc];ring
  refine ⟨?_,?_,?_⟩
  · intro r i hr hi
    have h:=field w (ell*e) 0 (r*e+i) (fun z=>x (z/e) (z%e)) m (address_lt _ _ _ _ hr hi) hx
    dsimp only at h;rw [(digits r i e hi).1,(digits r i e hi).2,Nat.zero_add] at h;exact h
  · intro r i hr hi
    have h:=field w (ell*e) (0+X.length) (r*e+i) (fun z=>y (z/e) (z%e)) m (address_lt _ _ _ _ hr hi) hy
    dsimp only at h;rw [(digits r i e hi).1,(digits r i e hi).2,Nat.zero_add,lx] at h
    convert h using 2;unfold yAddr;ring
  · intro i;have h:=field w e (0+X.length+Y.length) i f m i.isLt hc
    rw [show f i=c i by dsimp only [f];rw [dif_pos (show i.val<e from i.isLt)],Nat.zero_add,lx,ly] at h
    convert h using 2;unfold start;ring

theorem sizes (w ell n:ℕ):
    start w ell (n+1)+w*(n+1)≤bank w ell (n+1) ∧
    start w ell (n+1)+w*((n+1)*(n+1)*(n+1))=bank w ell (n+1):=by
  let e:=n+1
  have lo:1≤e:=by omega
  have lt:e≤e*e:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left e lo
  have more:e*e≤e*e*e:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (e*e) lo
  have scale:=Nat.mul_le_mul_left w (lt.trans more)
  have eq:start w ell e+w*(e*e*e)=bank w ell e:=by unfold start bank;ring
  exact ⟨(Nat.add_le_add_left scale (start w ell e)).trans_eq eq,eq⟩

def fullRows (w ell n q k:ℕ):List Row:=
  PermissionCompanionTable.tableRows w n (start w ell (n+1)) (bank w ell (n+1))++code_ w ell (n+1) q k

theorem evaluate {n w:ℕ} (ell q:ℕ) (k:Fin (n+1)) (hq:q<ell) (x y:ℕ→ℕ→Word w) (c:Fin (n+1)→Word w):
    let e:=n+1;let m:=memory (file ell x y c)
    view (rows 0 m (fullRows w ell n q k)) (answer w ell e q) w=encode w (value e q k x y (matrix c)):=by
  let e:=n+1;let m:=memory (file ell x y c);let u:=start w ell e;let z:=bank w ell e
  let prepared:=rows 0 m (PermissionCompanionTable.tableRows w n u z)
  have src:=raw ell x y c
  have h:=sizes w ell n
  have table:=PermissionCompanionTable.produced u z c m h.1 h.2.le src.2.2.2
  have inputs:∀a∈grid e q,ready prepared z (addr w ell e q k) (work q k x y (matrix c)) a:=by
    intro a hl
    obtain ⟨hr,hi,hj⟩:=PermissionCoordinateGrid.bounds hl
    obtain ⟨ax,by_,cz⟩:=positions w ell e q k hq k.isLt a hl
    have bound (t l:ℕ) (fit:t<l):w*t+w≤w*l:=by rw [←Nat.mul_succ];exact Nat.mul_le_mul_left w fit
    have p:=address_lt _ _ _ _ (hr.trans_lt hq) hi
    have p':=address_lt (q-a.1) a.2.2 ell e ((Nat.sub_le _ _).trans_lt hq) hj
    have px:xAddr w e a.1 a.2.1+w≤u:=bound _ _ (by omega)
    have py:yAddr w ell e (q-a.1) a.2.2+w≤u:=bound _ _ (by omega)
    refine ⟨ax,by_,cz,(below_view m prepared u _ w table.1 px).trans (src.2.1 _ _ (hr.trans_lt hq) hi),
      (below_view m prepared u _ w table.1 py).trans (src.2.2.1 _ _ ((Nat.sub_le _ _).trans_lt hq) hj),?_⟩
    have coef:=table.2 ⟨_,hi⟩ ⟨_,hj⟩ k
    have indices:tAddr w ell e a.2.1 a.2.2 k=u+w*((a.2.1*e+a.2.2)*e+k.val):=by unfold tAddr u start;ring
    change view prepared (tAddr w ell e a.2.1 a.2.2 k) w=encode w (matrix c a.2.1 a.2.2 k)
    rw [indices];simpa only [matrix,dif_pos k.isLt] using coef
  have val:=(PermissionCoordinateBlocks.evaluate w z prepared _ _ _ inputs).2
  rw [grid_len,eval_sum] at val
  dsimp only;rw [fullRows,rows_append];exact val

#print axioms raw
#print axioms evaluate
end Paper7.PermissionCompanionSource
