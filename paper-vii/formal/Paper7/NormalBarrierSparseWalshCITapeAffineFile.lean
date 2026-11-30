import Paper7.NormalBarrierSparseWalshCITapeAffineRows

/-! A uniform affine matrix/vector transducer on a standard binary
file containing both dimensions, the input vector, a row-major binary
matrix, and its offset. Its returned bits include every output lane. -/
namespace Paper7.NormalBarrier.SparseWalshCI.TapeAffine
open QuadraticVerifier RankReduction.Tape QuotientRecovery BinaryModulus.Physical
open NativeBinary NativeDfsControl NativeDfsControl.Files
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def dims (n b : ℕ) : Fin 2→ℕ := ![n,b]
def N : Term 2:=.var 0
def B : Term 2:=.var 1
def D : Term 2:=B.plus (N.times B)
def S : Term 2:=D.plus N
def code_ : Family 2:=all_ N B (.constant 0) B D S
def grid (u : Fin n→X b) := List.ofFn (fun k:Fin (n*b)=>let ij:=finProdFinEquiv.symm k;bit (u ij.1 ij.2))
def packet (x : X b) (u : Fin n→X b) (y : X n) := ShiftVector.bytes x++(grid u++ShiftVector.bytes y)
def affine (x : X b) (u : Fin n→X b) (y : X n) : X n := fun i=>y i+dot x (u i)
def file_ (x : X b) (u : Fin n→X b) (y : X n) := rawSource (by decide : 2≤252) (dims n b) (packet x u y)

theorem vec_at (x : X b) (i : Fin b) : memory (ShiftVector.bytes x) i.val=bit (x i) := by
  have hi:i.val<(ShiftVector.bytes x).length:=by simpa only [ShiftVector.size] using i.isLt
  simpa only [ShiftVector.bytes,List.get_eq_getElem,List.getElem_ofFn] using memory_at (ShiftVector.bytes x) ⟨i,hi⟩

theorem grid_at (u : Fin n→X b) (i : Fin n) (j : Fin b) : memory (grid u) (i.val*b+j.val:ℕ)=bit (u i j) := by
  let k : Fin (n*b):=finProdFinEquiv (i,j)
  have hv:k.val=i.val*b+j.val:=by change j.val+b*i.val=i.val*b+j.val;ac_rfl
  have hk:k.val<(grid u).length:=by simp [grid]
  rw [←hv]
  have result:=memory_at (grid u) ⟨k.val,hk⟩
  apply result.trans
  simp only [grid,List.get_eq_getElem,List.getElem_ofFn]
  change bit (u (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)=_
  simp [k]

theorem parity_seed (z : F) (f : ℕ→F) (k : ℕ) :
    SparseResidual.foldBits (fun i=>bit (f i)) (bit z) k=bit (z+∑i∈Finset.range k,f i) := by
  induction k with
  | zero=>simp [SparseResidual.foldBits]
  | succ k ih=>rw [SparseResidual.foldBits,ih,Finset.sum_range_succ,←add_assoc];exact (bit_add _ _).symm

theorem view_ (x : X b) (u : Fin n→X b) (y : X n) :
    let v:=dims n b
    view (rows 0 (memory (packet x u y)) (code_.rows v)) (D.eval v) n=ShiftVector.bytes (affine x u y) := by
  let v:=dims n b
  let m:=memory (packet x u y)
  have dv:D.eval v=b+n*b:=by change b+(N.times B).eval v=_;rw [Term.times_value];rfl
  have sv:S.eval v=b+n*b+n:=congrArg (·+n) dv
  have out:=matrix_value N B (.constant 0) B D S v m (by rw [dv];change 0+b≤_;omega)
    (by rw [dv];exact le_rfl) (by rw [sv,dv];exact le_rfl)
  have bx: (ShiftVector.bytes x).length=b:=ShiftVector.size x
  have gu: (grid u).length=n*b:=List.length_ofFn
  have L (j:Fin b) : m j.val=bit (x j) := by
    unfold m packet;rw [prefix_memory _ _ _ (bx.symm ▸ j.isLt)];exact vec_at x j
  have M_ (i:Fin n) (j:Fin b) : m (b+i.val*b+j.val:ℕ)=bit (u i j) := by
    have kn: i.val*b+j.val<n*b:=by have bound:=Nat.mul_le_mul_right b i.isLt;rw [Nat.succ_mul] at bound;omega
    have off:=suffix_memory (ShiftVector.bytes x) (grid u++ShiftVector.bytes y) (i.val*b+j.val)
    rw [bx] at off
    unfold m packet;rw [Nat.add_assoc,off,prefix_memory _ _ _ (gu.symm ▸ kn)]
    exact grid_at u i j
  have Y (i:Fin n) : m (b+n*b+i.val:ℕ)=bit (y i) := by
    have off:=suffix_memory (ShiftVector.bytes x) (grid u++ShiftVector.bytes y) (n*b+i.val)
    have inner:=suffix_memory (grid u) (ShiftVector.bytes y) i.val
    rw [bx] at off;rw [gu] at inner
    unfold m packet;rw [Nat.add_assoc,off,inner];exact vec_at y i
  change view (rows 0 m (code_.rows v)) (D.eval v) n=ShiftVector.bytes (affine x u y)
  rw [view_ofFn,ShiftVector.bytes];apply congrArg List.ofFn;funext i
  have hit:=out.1 i.val i.isLt
  change rows 0 m (code_.rows v) (D.eval v+i.val:ℕ)=
    SparseResidual.foldBits (fun j:ℕ=>m (0+j:ℕ) && m (b+i.val*b+j:ℕ)) (m (D.eval v+i.val:ℕ)) b at hit
  change rows 0 m (code_.rows v) (D.eval v+i.val:ℕ)=_
  rw [hit,dv,Y]
  trans SparseResidual.foldBits (fun j=>bit (PhysicalDot.vals x (u i) j)) (bit (y i)) b
  · apply fold_congr;intro j hj;let k : Fin b:=⟨j,hj⟩
    simp only [Nat.zero_add]
    rw [show m j=bit (x k) from L k,show m (b+i.val*b+j:ℕ)=bit (u i k) from M_ i k]
    simp only [PhysicalDot.vals,dif_pos hj,bit_mul,k]
  · rw [parity_seed,PhysicalDot.sum];rfl

structure Job where
  n : ℕ
  b : ℕ
  x : X b
  u : Fin n→X b
  y : X n

def source_ (j : Job) := file_ j.x j.u j.y
def output_ (j : Job) := ShiftVector.bytes (affine j.x j.u j.y)

theorem printed : Prints source_ output_ := by
  obtain ⟨D_,o,f,A,e,clock,reported⟩:=PermissionExposedSliceFile.ordinary code_ (by decide : 2≤252) D N
  apply (copy source_).raw clock;intro j
  exact (reported (dims j.n j.b) (packet j.x j.u j.y)).trans (view_ ..)

end Paper7.NormalBarrier.SparseWalshCI.TapeAffine
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeAffine.printed

