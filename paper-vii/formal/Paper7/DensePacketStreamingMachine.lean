import Paper7.DensePacketLocalFactor
import Paper7.NativeDfsLeafBareCost

/-! Real ordinary multitape evaluation of a prepared E4.1 packet.
The time charges every local factor on every actual mask. The space
bound is a polynomial in the input file alone. -/
noncomputable section
namespace Paper7.DensePacketRing.Packet
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.RingFiles
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativePackets CircuitBlocks.Boundary.BlockEntry
open scoped BigOperators

def input (p : Packet) : Bare.Problem := ⟨p.file,p.s,p.w,p.ell,p.cols+p.rows,p.cols⟩
def evaluated (p : Packet) := ∑ h ∈ Finset.range (2^p.cols),
  (∏ j, p.c j (digits p.cols h j)) * ∏ i, (⟨p,h⟩ : Masked).row i

def term (p : Packet) (h j : ℕ) : p.R := if hj : j < p.cols+p.rows then
  (⟨p,h⟩ : Masked).factor (finSumFinEquiv.symm ⟨j,hj⟩) else 0

theorem counted (p : Packet) :
    (∑ h ∈ Finset.range (2^p.cols), Product.total 1 (p.term h) (p.cols+p.rows)) = p.evaluated := by
  apply Finset.sum_congr rfl
  intro h _
  rw [Product.total_eq,one_mul,← Fin.prod_univ_eq_prod_range]
  simp only [term,dif_pos (Fin.isLt _)]
  rw [finSumFinEquiv.symm.prod_comp (Masked.factor ⟨p,h⟩),Fintype.prod_sum_type]
  rfl

theorem ordinary : ∃ M : Decider, ∃ o : Fin M.k, ∃ C d : ℕ, ∀ p : Packet,
    let N := p.input.source.length
    ∃ t ≤ (2^p.cols+1)*(C*(N+1)^d), FileCall.Returns M o (Fields.word p.input.source)
      (Fields.word (block p.s p.w p.ell p.evaluated)) t (C*(N+1)^d) := by
  obtain ⟨D,k,A,a,entry⟩ := Masked.factor_file
  obtain ⟨M,o,B,b,run_⟩ := Bare.run D k
  let per := fun n : ℕ => A*(6*(n+1))^a
  let base := fun n : ℕ => B*(n+1)^b
  have fee : PolyBound (fun n => base n+784*(n+1)*per n+256*per n) := by
    dsimp only [per,base]
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨C,d,pay⟩ := fee
  refine ⟨M,o,C,d,?_⟩
  intro p
  let n := p.input.source.length
  have parameters := Bare.source_extent p.input
  change p.file.length+p.s+p.w+p.ell+(p.cols+p.rows)+p.cols ≤ n at parameters
  have visit (h : ℕ) (_ : h < 2^p.cols) (j : ℕ) (live : j < p.cols+p.rows) :
      ∃ u ≤ per n, FileCall.Returns D k (Fields.word (pair (pair p.file (MaskFile.mask p.cols h)) (tally j)))
        (Fields.word (block p.s p.w p.ell (p.term h j))) u (per n) := by
    let ix := (⟨⟨p,h⟩,⟨j,live⟩⟩ : MainUniform.SumDispatch.Item (fun z : Masked => z.p.cols+z.p.rows))
    obtain ⟨u,hu,result⟩ := entry ix
    let key := pair (pair p.file (MaskFile.mask p.cols h)) (tally j)
    have length_ : key.length + 1 ≤ 6*(n+1) := by
      simp only [key,Product.pair_size,MaskFile.size,Files.tally,List.length_replicate]; omega
    have cap := Nat.mul_le_mul_left A (Nat.pow_le_pow_left length_ a)
    rw [term,dif_pos live]
    exact ⟨u,hu.trans cap,space_mono result cap⟩
  obtain ⟨t,ht,pr⟩ := run_ p.input p.term (per n) (per n) visit
  change t ≤ (2^p.cols+1)*(base n+784*(p.cols+p.rows+1)*per n) at ht
  change FileCall.Returns M o _ (Fields.word (block p.s p.w p.ell
    (∑ h ∈ Finset.range (2^p.cols), Product.total 1 (p.term h) (p.cols+p.rows)))) t (base n+256*per n) at pr
  rw [counted p] at pr
  have lev : p.cols+p.rows+1 ≤ n+1 := by omega
  have extra := Nat.mul_le_mul_right (per n) (Nat.mul_le_mul_left 784 lev)
  have bound : base n+784*(n+1)*per n+256*per n ≤ C*(n+1)^d := pay n
  change ∃ t ≤ (2^p.cols+1)*(C*(n+1)^d), FileCall.Returns M o _ _ t (C*(n+1)^d)
  exact ⟨t,ht.trans (Nat.mul_le_mul_left _ (by omega)),space_mono pr (by omega)⟩

variable {a B s w ell : ℕ} (G : Layout a B) (r : RowUnary G (Element s w ell)) (c : ColUnary G (Element s w ell))
variable (K : MatrixEntry G (Element s w ell))
def at_ (k : Fin B) : Packet := ⟨s,w,ell,G.rows k,G.cols k,r k,c k,K k⟩

theorem at_eq (k : Fin B) : (at_ G r c K k).evaluated = DenseRootPacketStream.packet G r c K k := by
  rw [DenseRootPacketStream.packet,DenseRootPacketStream.accum_sum]
  simp only [DenseRootPacketStream.indexed_prod,DenseRootPacketStream.indexed_sum]
  rfl

theorem packets_eq : (∏ k, (at_ G r c K k).evaluated) = small G r c K := by
  simp only [at_eq,← DenseRootPacketStream.correct, DenseRootPacketStream.run, DenseRootPacketStream.indexed_prod]

end Paper7.DensePacketRing.Packet
#print axioms Paper7.DensePacketRing.Packet.ordinary
#print axioms Paper7.DensePacketRing.Packet.packets_eq
