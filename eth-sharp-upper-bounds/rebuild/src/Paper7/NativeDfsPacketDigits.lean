import Paper7.NativePacketPublicData
import Paper7.NativePacketWeightRaw
import Paper7.QuadraticVerifierPhysicalMaskIncrement

/-! The ordinary binary mask is a bijection onto precisely one
fixed-width choice per actual packet row. Invalid choices contribute
zero, and the complete ring sum equals the created tensor entry. -/
noncomputable section
namespace Paper7.NativeDfsPacket
open FinitePrecision NativePackets NativeTiles ModeLabels SelectedRows SelectedPacket
open NativePacketPrivateBits WordSimulation
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def maskWord (r j:ℕ):Fin r→Bool:=fun i=>j.testBit i.val
def block (M h j:ℕ):Fin M→Fin h→Bool:=fun r i=>maskWord (M*h) j (finProdFinEquiv (r,i))
def rawEquiv (M h:ℕ):Fin (2^(M*h))≃(Fin M→Fin h→Bool) where
  toFun j:=block M h j.val
  invFun u:=(bitWord (flatten u)).toFin
  left_inv j:=by
    have bits_:flatten (block M h j.val)=bits (BitVec.ofFin j):=by
      funext i;change j.val.testBit (finProdFinEquiv ((finProdFinEquiv.symm i).1,(finProdFinEquiv.symm i).2)).val=_
      rw [Prod.mk.eta,Equiv.apply_symm_apply];rfl
    change (bitWord (flatten (block M h j.val))).toFin=j;rw [bits_,bitWord_bits,BitVec.toFin_ofFin]
  right_inv u:=by
    funext r i
    have at_:=(bitWord_digit (flatten u) (finProdFinEquiv (r,i)))
    simpa only [block,maskWord,flatten,Equiv.symm_apply_apply] using at_

theorem mask_file (M h j:ℕ):BitStream.low (M*h) j []=
    NativeMoment.indexFile h M (NativeMoment.natFile (fun i=>FiniteThreshold.number (block M h j i))):=by
  rw [←flattened,NativeBinary.low_digits];apply congrArg List.ofFn;funext i
  simp only [flatten,block,maskWord,Prod.mk.eta,Equiv.apply_symm_apply]

def term {a B d groups K w:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups) (small:d<a)
    (T:FinitePrecision.Word (a+1)) {A:Type} [CommRing A] (z:NativeWords.Word A w) (β:Address s d K) (p:Fin B) (g:Fin groups) (x:PBits L p g) (j:ℕ):NativeWords.Word A w:=
  let u:=block (L.rows p g) (PacketCount.bits d K) j
  if PacketCount.Valid L s u then PacketCount.weight L s small T z β p g x (PacketCount.readChoices L s u) else 0

theorem all_choices {a B d groups K w:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups) (small:d<a)
    (T:FinitePrecision.Word (a+1)) {A:Type} [CommRing A] (z:NativeWords.Word A w) (β:Address s d K) (p:Fin B) (g:Fin groups) (x:PBits L p g):
    ∑j∈Finset.range (2^(L.rows p g*PacketCount.bits d K)),term L s small T z β p g x j=
      entry L s small T z β p g x:=by
  let ev:=fun u:PacketCount.Raw L p g K=>if PacketCount.Valid L s u then PacketCount.weight L s small T z β p g x (PacketCount.readChoices L s u) else 0
  let good:=fun u:{u:PacketCount.Raw L p g K//PacketCount.Valid L s u}=>PacketCount.weight L s small T z β p g x (PacketCount.readChoices L s u.val)
  calc
    _=∑j:Fin (2^(L.rows p g*PacketCount.bits d K)),term L s small T z β p g x j.val:=(Fin.sum_univ_eq_sum_range _ _).symm
    _=∑u:PacketCount.Raw L p g K,ev u:=(rawEquiv _ _).sum_comp ev
    _=∑u:{u:PacketCount.Raw L p g K//PacketCount.Valid L s u},good u:=by
      rw [←Fintype.sum_subtype_add_sum_subtype (PacketCount.Valid L s) ev]
      have z:(∑u:{u:PacketCount.Raw L p g K//¬PacketCount.Valid L s u},ev u.val)=0:=by
        apply Finset.sum_eq_zero;intro u _;exact if_neg u.property
      rw [z,add_zero];apply Finset.sum_congr rfl;intro u _;exact if_pos u.property
    _=∑pick:PacketCount.Picks (n:=K) L s p g,PacketCount.weight L s small T z β p g x pick:=by
      rw [←(PacketCount.rawEquiv L s p g K).sum_comp good]
      apply Finset.sum_congr rfl;intro pick _
      change PacketCount.weight _ _ _ _ _ _ _ _ _ (PacketCount.readChoices _ _ (PacketCount.encodeChoices _ _ pick))=_
      rw [PacketCount.read_write]
    _=_:=(PacketCount.sum_picks L s small T z β p g x).symm

end Paper7.NativeDfsPacket
#print axioms Paper7.NativeDfsPacket.all_choices
