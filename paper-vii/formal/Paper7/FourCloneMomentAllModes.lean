import Paper7.FourCloneMomentCloneCube
import Paper7.FourCloneMomentCubeSlots
import Paper7.FourCloneMomentUnused

/-! All completed registers of the actual original four-clone network
at the one last node vanish at low precision, at every probe and
every actual tuple. The proof includes old tensors and all 64 child
sums. No assertion about individual source-child valuations is used. -/
noncomputable section
namespace Paper7.FourCloneMoment.CNF
open FinitePrecision NativePackets NativeTiles NativeNetwork SelectedRows SelectedPacket ModeLabels
open scoped Classical BigOperators
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (regular:∀v,GraphCutMoments.degree G v=3)
variable {R:Type} [CommRing R] (σ:V→Bool) {a B n:ℕ} (F:Packing (network G regular R σ) a B)
    (O:Ownership F 0 64) (s:Symbols B 64) (live:0<a) (printed:Printed O.tiles s) (z:R) (β:Address s 0 n)
include printed in
theorem all_divisibility:
    (2:R)^(safeSet G regular σ F).card ∣
      ∏g,contraction (SelectedRecurrence.childNet s live (Kernel.last a) z F O β g):=by
  let U:=safeSet G regular σ F
  let code:=freed G regular U;let choose:=pivot G U
  let N:=network G regular R σ
  have safe(e:Wire G) (taken:(code e).isSome=true):¬Routing.last_ F e:=by
    rcases e with ⟨p,side⟩;cases side
    · by_cases yes:cloneId G regular p∈U
      · have pick:= (Finset.mem_filter.mp yes).2
        exact pick (p,false) rfl
      · simp [code,freed,yes] at taken
    · simp [code,freed] at taken
  rw [Cube.outer F O s live (Kernel.last a) z β,Finset.sum_comm]
  apply Finset.dvd_sum;intro y _
  let value:=fun w:Wire G→Bool=>leftValue F y*(∏j,N.rval j w)*Cube.packetProduct F O s live (Kernel.last a) z β y w
  have vanishes(w:Wire G→Bool) (no:¬FreeBits.Agrees code choose w):value w=0:=by
    unfold value;rw [old_zero G regular U σ w no,mul_zero,zero_mul]
  change _∣∑w,value w
  rw [FreeBits.sum code choose (pivot_label G regular U) value vanishes]
  apply Finset.dvd_sum;intro q _
  let scalar:=leftValue F y*∏j,N.rval j (FreeBits.extract code q (fun _=>false))
  have reg:=Cube.times (Cube.constant (I:=U) scalar)
    (Cube.regular_slots F O s live printed z β code (FreeBits.fixed code q) safe y)
  have equal:(fun x:U→Bool=>value (FreeBits.extract code q x))=fun x=>
      scalar*Cube.packetProduct F O s live (Kernel.last a) z β y (Cube.patch code (FreeBits.fixed code q) x):=by
    funext x
    unfold value scalar
    rw [unchanged G regular U σ q x (fun _=>false)]
    exact congrArg (_*·) (congrArg (Cube.packetProduct F O s live (Kernel.last a) z β y)
      (funext (fun e=>FreeBits.linked code q x e)))
  have rep:Cube.Represented (fun x:U→Bool=>value (FreeBits.extract code q x)):=equal.symm ▸ reg
  simpa only [Fintype.card_coe] using Cube.represented _ rep
include printed in
theorem low_precision (M p:ℕ) (mass:M=24*Fintype.card V) (packing:B*2^a≤3*M) (bits:p≤M/6-3*M/2^a) (nilpotent:(2:R)^p=0):
    (∏g,contraction (SelectedRecurrence.childNet s live (Kernel.last a) z F O β g))=0:=by
  have h:=all_divisibility G regular σ F O s live printed z β
  have bound:=bits.trans (many_unused G regular σ F M mass packing)
  have zero:(2:R)^(safeSet G regular σ F).card=0:=by
    obtain ⟨k,eq_⟩:=Nat.exists_eq_add_of_le bound;rw [eq_,pow_add,nilpotent,zero_mul]
  rw [zero,zero_dvd_iff] at h;exact h
end Paper7.FourCloneMoment.CNF
#print axioms Paper7.FourCloneMoment.CNF.low_precision
