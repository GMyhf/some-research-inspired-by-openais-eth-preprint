import Paper7.DNNFExplicitNativeVacantFile
import Paper7.PermissionBareSeatPartition

/-! Place the true subdivision endpoints in the unmarked half and pair
the remaining physical seats in their actual column-major order. -/
namespace Paper7.DNNF.Explicit.NativeLayout
open SourceSeats ExposureSeats PermissionExposedFirstFit PermissionBareSegmentBits PermissionBareWholeSlots
open PermissionBareVacancyRank

def rawSeat (a b:ℕ):Seat a 64 b≃(Fin (64^a)×Fin (64^a))×Fin (reserveCount a b):=
  (chart a 64 b).trans ((finFunctionFinEquiv.prodCongr finFunctionFinEquiv).prodCongr (within a b).symm)

theorem halfHeight (N:ℕ):reserveCount (short N+2) (half N)=capacity N+capacity N:=by
  change half N*4*2^(short N+2)=(2*half N*4*2^(short N))+(2*half N*4*2^(short N))
  rw [pow_add];ring

def halfID (N:ℕ):Seat (short N+2) 64 (half N)≃Fin (arraySize (buckets N) (capacity N+capacity N)):=
  (((rawSeat (short N+2) (half N)).trans (dense (width_ (short N)) _)).trans
    (finCongr (by rw [full_count,halfHeight];unfold arraySize PermissionBareWholeSlots.span buckets;ring)))

theorem id_value (N:ℕ) (s:Seat (short N+2) 64 (half N)):
    (halfID N s).val=coord (buckets N) (capacity N+capacity N)
      (finFunctionFinEquiv (cell s).1).val (finFunctionFinEquiv (cell s).2).val
      ((within (short N+2) (half N)).symm (s.1.2,s.2)).val:=by
  let p:=rawSeat (short N+2) (half N) s
  change (dense (width_ (short N)) (reserveCount (short N+2) (half N)) p).val=_
  rw [dense_value]
  unfold coord
  exact congrArg₂ (fun w h=>(p.1.2.val*w+p.1.1.val)*h+p.2.val) (full_count _) (halfHeight _)

variable (N:ℕ) [NeZero N]
def holeNum:=holeCount (capacity N) (wires N) (capacity N+capacity N) (endpointPair N)
def pads:=holeNum N/2
theorem fitsOld (i:Fin (wires N)) (b:Bool):ordinal (capacity N) (endpointPair N) i.val b<capacity N:=
  ordinal_lt (capacity N) _ _ _ b (slack N) (fun r=>((monotone_mass _ r) i.isLt).trans (sparse (indexed N) 9 (degree N) r))

theorem holeEven:Even (holeNum N):=even_prefix _ _ (endpointPair N) (positive N) (fitsOld N) (4096*buckets N)
def pairID:(Fin (pads N)×Bool)≃Fin (holeNum N):=
  (((Equiv.refl _).prodCongr finTwoEquiv.symm).trans finProdFinEquiv).trans (finCongr
    (by obtain ⟨x,h⟩:=holeEven N;change holeNum N/2*2=holeNum N;omega))

theorem pair_val (p:Fin (pads N)) (s:Bool):(pairID N (p,s)).val=2*p.val+s.toNat:=by
  cases s <;>change _+2*p.val=2*p.val+_ <;>rw [Nat.add_comm] <;>rfl

def halfSeat:=Seat (short N+2) 64 (half N)
noncomputable def seats:((Wire N×Bool)⊕(Fin (pads N)×Bool))≃halfSeat N:=
  ((Equiv.sumCongr ((wireId N).prodCongr (Equiv.refl _)) (pairID N)).trans
    (partition (capacity N) (wires N) (capacity N+capacity N) (endpointPair N) (Nat.le_add_right ..) (fitsOld N))).trans
    (halfID N).symm

theorem old_id (e:Wire N) (b:Bool):(halfID N (seats N (.inl (e,b)))).val=
    wire (capacity N) (endpointPair N) (capacity N+capacity N) ((wireId N e).val,b):=by
  change (halfID N ((halfID N).symm _)).val=_
  rw [Equiv.apply_symm_apply];rfl

theorem pad_id (p:Fin (pads N)) (b:Bool):(halfID N (seats N (.inr (p,b)))).val=
    select_ (baseFlags N) (arraySize (buckets N) (capacity N+capacity N)) (2*p.val+b.toNat):=by
  change (halfID N ((halfID N).symm _)).val=_
  rw [Equiv.apply_symm_apply,←pair_val N p b];rfl

end Paper7.DNNF.Explicit.NativeLayout
#print axioms Paper7.DNNF.Explicit.NativeLayout.seats
