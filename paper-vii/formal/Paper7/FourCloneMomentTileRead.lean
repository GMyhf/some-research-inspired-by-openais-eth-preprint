import Paper7.FourCloneMomentMomentBudget
import Paper7.FourCloneMomentPinAddresses
import Paper7.FourCloneMomentNativeWord
import Paper7.FourCloneMomentDecode

/-! A single original source tile. Every real unary in its measured
positions contributes Z times its own pin bit, while its remaining
physical positions provide the explicit background sum. The inputs
to the decoder are native words at the actual source precision. -/
noncomputable section
namespace Paper7.FourCloneMoment.CNF
open NativeNetwork NativePackets ModeLabels Locations FinitePrecision
open scoped Classical BigOperators Polynomial
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (regular:∀v,GraphCutMoments.degree G v=3)
variable {R:Type} [CommRing R] (σ:V→Bool) {a B r:ℕ} (F:Packing (network G regular R σ) a B)
    (O:Ownership F 0 r) (s:Symbols B r)
def polarity (e:Wire G):Bool:=match e.1 with |.inl v=>σ v|_=>false
theorem pin_marked (g:Fin r) (z:Ports G regular σ F O g) (v:V) (same:z.2.val=pinWire G v)
    (miss:¬Routing.last_ F (pinWire G v)):
    Columns.marked (natWeight G regular σ F O g) z.1 (fun bits=>(bits z.2).toNat)=
      baseNat G regular σ F O g*(σ v).toNat:=by
  obtain ⟨⟨u,hu⟩,⟨e,he⟩⟩:=z
  change e=pinWire G v at same;subst e;cases he;subst g
  let A:=placedPin G regular σ F O v;let j:=pinAt (R:=R) G regular σ v
  let w:=natWeight G regular σ F O (O.cg (pinCol G v))
  change Columns.numerator w A (fun bits=>(bits j).toNat)*(∏i∈Finset.univ.erase A,Columns.mass w i)=
    (∏i,Columns.mass w i)*(σ v).toNat
  obtain ⟨unit,num⟩:=pin_moments G regular σ F O v miss
  rw [num,←Finset.mul_prod_erase Finset.univ (Columns.mass w) (Finset.mem_univ A),unit,one_mul,mul_comm]
def localMark (t:TileKey B r) (j:Fin (cells G regular σ F O t)):ℕ:=
  let z:=atPort G regular σ F O t.1 t.2.1 t.2.2 j
  Columns.marked (natWeight G regular σ F O t.2.1) z.1 (fun x=>(x z.2).toNat)
def signAt (t:TileKey B r) (j:Fin (cells G regular σ F O t)):Bool:=polarity G σ (allPorts G regular σ F O ⟨t,j⟩)
def background (t:TileKey B r) (b:ℕ):ℤ:=∑j∈Finset.univ\positions G regular σ F O t,
  (O.tiles.indices t.1 t.2.1 t.2.2 j:ℤ)^b*(localMark G regular σ F O t j:ℤ)
theorem pin_contribution (t:TileKey B r) (j:Fin (cells G regular σ F O t)) (taken:j∈positions G regular σ F O t)
    (miss:∀v,¬Routing.last_ F (pinWire G v)):
    localMark G regular σ F O t j=baseNat G regular σ F O t.2.1*(signAt G regular σ F O t j).toNat:=by
  obtain ⟨v,hv⟩:∃v,allPorts G regular σ F O ⟨t,j⟩=pinWire G v:=(Finset.mem_filter.mp taken).2
  have sign:signAt G regular σ F O t j=σ v:=by rw [signAt,hv];rfl
  rw [sign];exact pin_marked G regular σ F O t.2.1 _ v hv (miss v)
theorem tile_identity (k:Fin B) (u:Tile 0) (miss:∀v,¬Routing.last_ F (pinWire G v)) (b:ℕ):
    let t:TileKey B r:=(k,src s k u,u);let pins:=positions G regular σ F O t
    (momentNat G regular σ F O s k u b:ℤ)=background G regular σ F O t b+
      (baseNat G regular σ F O t.2.1:ℤ)*∑j∈pins,bit (signAt G regular σ F O t j)*(O.tiles.indices k t.2.1 u j:ℤ)^b:=by
  let t:TileKey B r:=(k,src s k u,u);let pins:=positions G regular σ F O t
  let idx:=fun j:Fin (cells G regular σ F O t)=>(O.tiles.indices k t.2.1 u j:ℤ)
  let summand:=fun j:Fin (cells G regular σ F O t)=>idx j^b*(localMark G regular σ F O t j:ℤ)
  have eq_: (momentNat G regular σ F O s k u b:ℤ)=∑j,summand j:=by
    unfold momentNat;push_cast;rfl
  rw [eq_,←Finset.sum_sdiff (f:=summand) (Finset.subset_univ pins)]
  change (∑j∈_,summand j)+(∑j∈pins,summand j)=_+_
  apply congrArg₂ (·+·) rfl
  rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j taken
  have convert (v:Bool):(v.toNat:ℤ)=bit v:=by cases v <;>rfl
  simp only [summand,pin_contribution G regular σ F O t j taken miss,Nat.cast_mul,convert,idx];ring
theorem recover_tile (k:Fin B) (u:Tile 0) (miss:∀v,¬Routing.last_ F (pinWire G v)):
    let t:TileKey B r:=(k,src s k u,u);let pins:=positions G regular σ F O t
    let lab:=fun j:Fin pins.card=>O.tiles.indices k t.2.1 u ((enumerate pins j).val)
    recover lab (fun b=>background G regular σ F O t b.val)
      (fun b=>(momentNat G regular σ F O s k u b.val:ℤ))=fun j=>signAt G regular σ F O t (enumerate pins j).val:=by
  let t:TileKey B r:=(k,src s k u,u);let pins:=positions G regular σ F O t
  let lab:=fun j:Fin pins.card=>(O.tiles.indices k t.2.1 u (enumerate pins j).val)
  let bits:=fun j:Fin pins.card=>signAt G regular σ F O t (enumerate pins j).val
  let z:ℤ:=baseNat G regular σ F O t.2.1
  let back:=fun b:Fin pins.card=>background G regular σ F O t b.val
  have id_:Function.Injective lab:=((O.tiles.indices k t.2.1 u).injective.comp Subtype.val_injective).comp (enumerate pins).injective
  have same(b:Fin pins.card):(momentNat G regular σ F O s k u b.val:ℤ)=raw lab z back (fun j=>bit (bits j)) b:=by
    rw [tile_identity G regular σ F O s k u miss];unfold raw integerMoments
    apply congrArg₂ (·+·) rfl;apply congrArg (z*·)
    rw [←Finset.sum_attach]
    exact ((enumerate pins).sum_comp (fun j:pins=>bit (signAt G regular σ F O t j.val)*(O.tiles.indices k t.2.1 u j.val:ℤ)^b.val)).symm
  change recover lab back _=bits
  simp_rw [same];apply decode lab id_ z _ back bits
  exact ne_of_gt (by dsimp only [z];exact_mod_cast base_positive G regular σ F O t.2.1)
end Paper7.FourCloneMoment.CNF
#print axioms Paper7.FourCloneMoment.CNF.recover_tile
