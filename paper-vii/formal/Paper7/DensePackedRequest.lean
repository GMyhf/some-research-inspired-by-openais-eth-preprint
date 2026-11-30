import Paper7.DenseLocalGeometry

/-! The physical root data family. Its input has the two original
table banks and the printed edge/slot layout. Its mathematical sample
targets and scalar packet are computed from the same source data. -/
noncomputable section
namespace Paper7.DenseCreation
open DensePacketRing NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.RingFiles
open MainUniform MainUniform.Numbers MainUniform.SumDispatch FinitePrecision
open NativePackets NativeDfsActive.Probe NativeDfsLagrange.Original
open scoped BigOperators
attribute [local irreducible] Computes Prints
set_option maxHeartbeats 650000

structure Packed where
  m : ℕ
  p : ℕ
  bits : 0<p
  b : ℕ
  left : DenseMarginalFile.Side m 2 p
  right : DenseMarginalFile.Side m 2 p
  s : ℕ
  w : ℕ
  prec : 0<w
  a : ℕ
  B : ℕ
  t : FinitePrecision.Word (a+1)
  d : ℕ
  G : Layout a B
  rows : Row G ≃ Fin m
  cols : Col G ≃ Fin m
  room : wires G*(2^(a+1)-1)+1 ≤ 2^PermissionModulusSchedule.degree s

namespace Packed
def L (u : Packed) : SideInput := ⟨u.m,u.p,u.b,u.bits,u.left⟩
def R (u : Packed) : SideInput := ⟨u.m,u.p,u.b,u.bits,u.right⟩
def N (u : Packed) := wires u.G*(2^(u.a+1)-1)+1
def geom (u : Packed) (k : Fin u.B) : Geometry u.m u.m u.a := ⟨u.G.rows k,u.G.cols k,
  fun i => ⟨u.rows ⟨k,i⟩,u.G.rowSlot k i⟩,fun j => ⟨u.cols ⟨k,j⟩,u.G.colSlot k j⟩⟩
def fields (u : Packed) : Fin 8→ℕ := ![u.s,u.w,2^u.a,u.t.val,u.d,u.B,u.m,u.a]
def record (u : Packed) := Records.serial (List.ofFn (fun k => (u.geom k).file))
def public_ (u : Packed) := pair (tuple u.fields) u.record
def raw (u : Packed) := pair u.public_ (pair u.L.source u.R.source)
def archive (u : Packed) := pair u.public_ (pair u.L.archive u.R.archive)
def loc (u : Packed) (j : Fin u.N) (k : Fin u.B) : Local :=
  ⟨u.L,u.R,u.s,u.w,u.a,u.t,j.val,j.isLt.trans_le u.room,u.geom k⟩
def factor (u : Packed) := u.L.sideWeight u.w * u.R.sideWeight u.w
def dummy (u : Packed) := DensePacketRing.scalar u.s u.w 1 (u.factor : Element u.s u.w 1)
def family (u : Packed) (j : Fin u.N) : Family where
  s := u.s
  w := u.w
  ell := 1
  n := u.B
  cap := 2^u.a
  units := Fin.cons u.dummy (fun k => (u.loc j k).contents)
  limit := by
    intro k
    refine Fin.cases (by simp [dummy,DensePacketRing.scalar]) (fun i => ?_) k
    simpa only [Fin.cons_succ,Fintype.card_fin] using Fintype.card_le_of_injective _ (u.G.col_inj i)
def node (u : Packed) : Node where
  s := u.s
  w := u.w
  ell := 1
  packs := u.B
  cap := 2^u.a
  last := wires u.G*(2^(u.a+1)-1)
  retained := u.d
  contents := fun j => (u.family j).units
  limit := fun j => (u.family j).limit
  prec := u.prec
  thick := by decide
  room := u.room

theorem acquire : Computes raw archive :=
  (copy raw).computes.first.both
    (((copy raw).computes.second.first.then_ (SideInput.computed.reindex L)).both
      ((copy raw).computes.second.second.then_ (SideInput.computed.reindex R)))

theorem field_ (i : Fin 8) : MainUniform.Numbers.N archive (fun u => u.fields i) :=
  (copy archive).computes.first.first.then_ (tuple_field fields i).computes

theorem n_eq (u : Packed) : wires u.G = u.m := by
  have h := Fintype.card_congr u.rows
  simpa only [Row,Fintype.card_sigma,Fintype.card_fin,wires] using h

theorem n_file : MainUniform.Numbers.N archive N := by
  let sz := mul (field_ 6) (minus (mul (field_ 2) (const archive 2)) (const archive 1))
  apply (plus sz (const archive 1)).congr
  intro u;apply congrArg tally;change u.m*(2^u.a*2-1)+1=u.N
  rw [N,n_eq,pow_succ]

theorem factor_word : Words.Out archive Packed.w factor := by
  have la : Computes archive (SideInput.archive ∘ L) := (copy archive).computes.second.first
  have ra : Computes archive (SideInput.archive ∘ R) := (copy archive).computes.second.second
  exact Words.arithmetic archive Packed.w _ _ .mul
    (SideInput.weight L Packed.w la (field_ 1) Packed.prec)
    (SideInput.weight R Packed.w ra (field_ 1) Packed.prec)

attribute [local irreducible] factor SideInput.archive SideInput.sideWeight

theorem scalar_word : DensePacketRing.Out archive Packed.s Packed.w (fun _=>1) (fun u=>(u.factor:Element u.s u.w 1)) :=
  as_element Packed.s Packed.w factor (field_ 0) (field_ 1) factor_word

theorem difference_word : DensePacketRing.Out archive Packed.s Packed.w (fun _=>1)
    (fun u=>(u.factor:Element u.s u.w 1)-(u.factor:Element u.s u.w 1)) := by
  have zero := Words.arithmetic archive Packed.w factor factor .sub factor_word factor_word
  apply (as_element Packed.s Packed.w (fun u=>u.factor-u.factor) (field_ 0) (field_ 1) zero).congr
  intro u;exact congrArg (RingFiles.block u.s u.w 1) (Int.cast_sub _ _)

attribute [local irreducible] RingFiles.block

def scalarPacket (u : Packed) := u.dummy.packet

theorem row_zero : Computes (key archive (n:=Packet.rows ∘ scalarPacket)) (fun z => (scalarPacket z.1).row0.row z.2) := by
  change Computes (key archive (n:=fun _ => 1)) (fun z => RingFiles.block z.1.s z.1.w 1 (z.1.factor : Element z.1.s z.1.w 1))
  exact (SumDispatch.source archive (fun _ => 1)).then_ (scalar_word.reindex Sigma.fst)

theorem row_difference : Computes (key archive (n:=Packet.rows ∘ scalarPacket)) (fun z => (scalarPacket z.1).delta.row z.2) := by
  change Computes (key archive (n:=fun _ => 1)) (fun z => RingFiles.block z.1.s z.1.w 1 ((z.1.factor:Element z.1.s z.1.w 1)-z.1.factor))
  exact (SumDispatch.source archive (fun _ => 1)).then_ (difference_word.reindex Sigma.fst)

theorem no_col (b : Bool) : Computes (key archive (n:=Packet.cols ∘ scalarPacket)) (fun z => ((scalarPacket z.1).column b).row z.2) := by
  apply (constant _ []).computes.congr;intro z;exact Fin.elim0 z.2

theorem no_kernel : Computes (key archive (n:=fun u=>(scalarPacket u).rows*(scalarPacket u).cols)) (fun z => (scalarPacket z.1).matrix.row z.2) := by
  apply (constant _ []).computes.congr;intro z;exact Fin.elim0 z.2

theorem dummy_file : Computes archive (fun u => u.dummy.packet.input.source) :=
  DensePacketRing.prepared scalarPacket (field_ 0) (field_ 1)
    (const _ 1) (const _ 1) (const _ 0) row_zero row_difference no_col no_kernel

end Packed
end Paper7.DenseCreation
#print axioms Paper7.DenseCreation.Packed.acquire
#print axioms Paper7.DenseCreation.Packed.dummy_file
