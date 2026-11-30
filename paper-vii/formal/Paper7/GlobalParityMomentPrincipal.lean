import Paper7.GlobalParityMomentCellFile
import Paper7.GlobalParityMomentLowFile
import Paper7.NativeDfsParameterTuple
import Paper7.NativeDfsBatchLoop

/-! Row and column indices for the lifted leading Hankel submatrix
are decoded in the same order as the actual signed Bareiss input.
Only the low cell of each zero-or-one integer is nonzero. -/
noncomputable section
namespace Paper7.GlobalParityMoment
open NativeDfsControl NativeDfsControl.Files GlobalParityBinaryTower GlobalParityBinaryQuadratic
open NativeBinary QuadraticVerifier.RankReduction.Tape PermissionGaussianMinors PermissionGaussianCapacity
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Matrix
open scoped BigOperators Classical
structure Principal where
  i:ℕ
  t:ℕ
  k:ℕ
  positive:0<k
  inside:k≤t
  values:Fin (2*t-1)→(tower i).K
def Principal.m (p:Principal):=width p.i
def Principal.d (p:Principal):=p.k*p.m
def Principal.ns (p:Principal):Fin 3→ℕ:=![p.m,p.t,p.k]
def Principal.file (p:Principal):=Files.pair (tuple p.ns) (transcript p.i p.values)
def Principal.H (p:Principal):Matrix (Fin p.k) (Fin p.k) (tower p.i).K:=fun r s=>
  p.values ⟨r.val+s.val,by have:=r.isLt;have:=s.isLt;have:=p.inside;omega⟩
def Principal.job (p:Principal):Determinant:=⟨p.d,lifted (tower p.i) p.H,GlobalParityMoment.height (tower p.i) p.H⟩
def Principal.prec (p:Principal):=precision p.d 0
def Principal.regular (p:Principal):Bool:=decide (p.H.det≠0)
theorem nonempty_dim (p:Principal):0<p.d:=Nat.mul_pos p.positive (by rw [Principal.m,dimension];exact Nat.two_pow_pos _)
abbrev Entry:=Σp:Principal,Fin (p.d*p.d)
def outerRow (y:Entry):Fin y.1.d:=⟨y.2.val/y.1.d,(Nat.div_lt_iff_lt_mul (nonempty_dim _)).mpr y.2.isLt⟩
def outerCol (y:Entry):Fin y.1.d:=⟨y.2.val%y.1.d,Nat.mod_lt _ (nonempty_dim _)⟩
def splitRow (y:Entry):Fin y.1.k×Fin y.1.m:=finProdFinEquiv.symm (outerRow y)
def splitCol (y:Entry):Fin y.1.k×Fin y.1.m:=finProdFinEquiv.symm (outerCol y)
def location (y:Entry):Cell:=let r:=splitRow y;let c:=splitCol y
  ⟨y.1.i,2*y.1.t-1,y.1.values,⟨r.1.val+c.1.val,by have:=r.1.isLt;have:=c.1.isLt;have:=y.1.inside;omega⟩,c.2,r.2⟩
def cellWord (y:Entry):Word:=(location y).value::List.replicate y.1.prec false
theorem digits (p:ℕ) (x:F):encode (p+1) (zeroOne x:FinitePrecision.Word (p+1))=bit x::List.replicate p false:=by
  rcases GlobalParityCoordinates.bit x with h|h <;>rw [h]
  · have eq:(zeroOne (0:F):FinitePrecision.Word (p+1))=((0:ℕ):FinitePrecision.Word (p+1)):=by norm_num [zeroOne]
    rw [eq,encode_cast,BitStream.low];simp [low_zero,bit]
  · have eq:(zeroOne (1:F):FinitePrecision.Word (p+1))=((1:ℕ):FinitePrecision.Word (p+1)):=by norm_num [zeroOne]
    rw [eq,encode_cast,BitStream.low];simp [low_zero,bit]
theorem actual_word (y:Entry):cellWord y=
    encode (y.1.prec+1) (PermissionGaussianTables.ints y.1.job.z (y.2.val/y.1.d) (y.2.val%y.1.d):FinitePrecision.Word (y.1.prec+1)):=by
  change cellWord y=encode (y.1.prec+1) ((PermissionGaussianTables.ints y.1.job.z (outerRow y).val (outerCol y).val:ℤ):FinitePrecision.Word (y.1.prec+1))
  rw [PermissionGaussianTables.at_];exact (digits _ _).symm
def piece (p:Principal) (j:ℕ):Word:=if h:j<p.d*p.d then cellWord ⟨p,⟨j,h⟩⟩ else []
theorem matrix_file (p:Principal):NativeDfsBatch.collected (piece p) (p.d*p.d)=p.job.bytes:=by
  unfold NativeDfsBatch.collected Determinant.bytes PermissionGaussianBoot.file PermissionCoordinateInput.xBlock PermissionCoordinateInput.words
  apply List.flatMap_congr;intro j mem;have h:=List.mem_range.mp mem
  rw [piece,dif_pos h];exact actual_word _
theorem sign_ (p:Principal):bit (p.job.z.det:F)=p.regular:=by
  have eq:((p.job.z.det:F)≠0)↔p.H.det≠0:=low_det _ _
  unfold Principal.regular bit
  rcases GlobalParityCoordinates.bit (p.job.z.det:F) with v|v
  · have h:p.H.det=0:=by by_contra e;exact eq.mpr e v
    simp [v,h]
  · have h:p.H.det≠0:=eq.mp (v.trans_ne one_ne_zero)
    simp [v,h]
#print axioms matrix_file
#print axioms sign_
end Paper7.GlobalParityMoment
end
