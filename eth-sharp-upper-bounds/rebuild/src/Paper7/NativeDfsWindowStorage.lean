import Paper7.NativeDfsRootedStorage
/-! All cursor snapshots have the width installed in the first physical
step. No unary encoding of the exponentially large step index is ever
stored in a saved frame. The other ticket fields have polynomial
length in the current rooted frame. -/
noncomputable section
namespace Paper7.NativeDfsActive.Storage
open NativeDfsControl NativeDfsControl.Files NativeDfsNetwork NativeDfsNetwork.Directory.Creation NativeDfsLeaf
open NativeDfsBudget.Masked.Runtime NativeDfsLagrange NativeDfsLagrange.Original
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
variable {α:Type u} {N:α→ℕ}

namespace Small

theorem tally_ {v:α→ℕ} (h:Small N v):Small N (fun x=>(Files.tally (v x)).length):=by simpa only [Files.tally,List.length_replicate] using h
theorem measured {a:α→Word} {v:α→ℕ} (h:Small N (fun x=>(a x).length)) (f:Prints a (fun x=>Files.tally (v x))):Small N v:=by
  simpa only [Files.tally,List.length_replicate] using h.written f

theorem supplement {p:α→Parent} (h:Small N (fun x=>(p x).rooted.length)):
    Small N (fun x=>(p x).file.length) ∧ Small N (fun x=>(p x).rootDims.length):=by
  constructor <;> apply h.of_le <;> intro x <;> change _≤(Files.pair (p x).rootDims (p x).file).length <;> rw [Product.pair_size] <;> omega

theorem dimensions {p:α→Parent} (h:Small N (fun x=>(p x).rooted.length)) (j:Fin 9):Small N (fun x=>(p x).fields j):=
  h.supplement.1.measured ((NativeDfsActive.field j).reindex p)

theorem point {u:α→NodePoint} (h:Small N (fun x=>(u x).parent.rooted.length)):Small N (fun x=>(u x).file.length):=by
  apply h.supplement.1.pair;apply tally_
  have e:Small N (fun x=>(u x).parent.site.E):=h.dimensions 0
  apply ((const N 2).mul e).of_le;intro x
  have t:=ZMod.val_lt (u x).point.val
  calc _≤2^((u x).parent.site.a+1):=t.le
       _≤_:=by rw [pow_succ'];exact Nat.mul_le_mul_left _ (area _)

theorem pointField {u:α→NodePoint} (h:Small N (fun x=>(u x).parent.rooted.length)) (j:Fin 9):Small N (fun x=>(u x).sheet j):=
  h.point.measured ((NodePoint.field j).reindex u)

theorem sample {u:α→NodePoint} {j:α→ℕ} (Y:(x:α)→ℕ→(u x).algebra) (h:Small N (fun x=>(u x).parent.rooted.length))
    (small:Small N j):Small N (fun x=>(samples (u x).parent.site.scale ((u x).sheet 7) (u x).parent.ell (j x) (Y x)).length):=by
  simp only [samples,vector_length,NativeJetStore.size]
  have s:Small N (fun x=>(u x).parent.site.scale):=h.dimensions 3
  have degree:=((const N 4).mul (s.add (const N 2))).of_le (b:=fun x=>PermissionModulusSchedule.degree (u x).parent.site.scale) (fun _=>exponent_limit _)
  exact ((h.pointField 7).mul ((h.dimensions 7).mul degree)).mul small

theorem word_ {v:α→Visit} (y:(x:α)→(v x).algebra) (h:Small N (fun x=>(v x).q.z.rooted.length)):
    Small N (fun x=>((v x).word (y x)).length):=by
  simp only [Visit.word,RingFiles.width]
  have s:Small N (fun x=>(v x).q.s.scale):=h.dimensions 3
  have d:=((const N 4).mul (s.add (const N 2))).of_le (b:=fun x=>PermissionModulusSchedule.degree (v x).q.s.scale) (fun _=>exponent_limit _)
  exact ((h.dimensions 7).mul d).mul (h.pointField (u:=fun x=>(v x).point) 7)

theorem visit {v:α→Visit} (h:Small N (fun x=>(v x).q.z.rooted.length)):Small N (fun x=>(v x).file.length):=by
  have group:Small N (fun x=>(v x).q.file.length):=
    (h.point (u:=fun x=>(v x).point)).pair (((const N 64).of_le (fun x=>(v x).q.g.isLt.le)).tally_)
  exact group.pair (((h.pointField (u:=fun x=>(v x).point) 8).of_le (fun x=>(v x).within_.le)).tally_)

theorem ticket {z:α→Ticket} (h:Small N (fun x=>(z x).q.z.rooted.length)):Small N (fun x=>(z x).file.length):=by
  have cap:Small N (fun x=>mass (z x)):=by
    let v:=fun x=>(z x).visit.point
    exact ((((((h.dimensions 0).add (h.dimensions 1)).add (h.dimensions 2)).add (h.dimensions 3)).add (h.pointField (u:=v) 7)).add (h.dimensions 7)).add (h.dimensions 8)
  obtain ⟨A,e,stored⟩:=birth
  have addr:Small N (fun x=>(z x).address.length):=by
    apply (cap.polynomial A e).of_le;intro x;apply le_trans _ (stored (z x))
    change _≤(Archive.stamp (z x).key (z x).record).length
    rw [stamp_length];apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _))
    change _≤(true::Files.pair (Files.tally (z x).w) (Files.pair (Files.tuple (z x).header) (Files.pair (z x).q.z.geometry ((z x).arg.payload++(z x).address)))).length
    simp only [List.length_cons,Product.pair_size,List.length_append];omega
  exact (h.visit (v:=fun x=>(z x).visit)).pair addr
end Small

theorem bank_room (f:Cursor.Frame) (i:ℕ):(Cursor.Visit.mk f i).source.length≤(Cursor.Visit.mk f 0).source.length+8*(Cursor.Visit.mk f 0).bank.length:=by
  simp only [Cursor.Visit.source,Cursor.Visit.raw,Fields.bits,List.length_ofFn,NativeGraphQuery.wire_size]
  have h:(f.saved i).length≤(Cursor.Visit.mk f 0).bank.length:=by
    cases i with
    | zero=>exact Nat.zero_le _
    | succ k=>change (NativeBinary.view _ 0 f.width).length≤(NativeBinary.view _ 0 f.width).length
              simp only [NativeBinary.view_length,Nat.le_refl]
  omega

namespace Small
theorem window {u:α→NodePoint} (i:α→ℕ) (h:Small N (fun x=>(u x).parent.rooted.length)):
    Small N (fun x=>(Cursor.Visit.mk (u x).bank (i x)).source.length):=by
  let zero:=fun x=>Cursor.Visit.mk (u x).bank 0
  have init:Small N (fun x=>(zero x).source.length):=h.point.written (NodePoint.cursor.reindex u)
  have first_:Small N (fun x=>(zero x).bank.length):=init.written (Cursor.bank.reindex zero)
  exact (init.add ((const N 8).mul first_)).of_le (fun x=>bank_room _ _)
end Small
end Paper7.NativeDfsActive.Storage
#print axioms Paper7.NativeDfsActive.Storage.Small.window
#print axioms Paper7.NativeDfsActive.Storage.Small.ticket
