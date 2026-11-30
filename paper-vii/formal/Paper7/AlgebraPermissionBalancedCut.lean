import Paper7.AlgebraPermissionBalancedMinor
import Paper7.NormalBarrierDeliveryTree

/-! Pass from the same physical table to an arbitrary partition of the
actual loopless arcs, including a child edge of any binary terminal tree.
The target is defined on every legal fill of the two original arc arrays. -/
namespace Paper7.PermissionBalancedCut
open Finset MixedDraw HCSwitch CopyCuts PermissionBalancedFour PermissionBalancedMinor PermissionFourTables PermissionFourPhysical
  PermissionFourDeterminant PermissionBridgeReach
open scoped Classical
variable {N K:ℕ}
abbrev Side (C:Fin N×Fin N→Bool)(c:Bool):= {e:Edge N//C e.val=c}→Bool
def fill (C:Fin N×Fin N→Bool)(x:Side C false)(y:Side C true)(e:Edge N):Bool:=
    if w:C e.val=true then y ⟨e,w⟩ else x ⟨e,Bool.eq_false_iff.mpr w⟩
def raw (bits:Edge N→Bool):Graph (Fin N):=fun u v=>if ne:u≠v then bits ⟨(u,v),decide_eq_true ne⟩ else false
def positivePins (j:Fin K)(bits:Edge N→Bool)(p:Port N K):Bool:=if p.2=j then bits p.1 else true

inductive Target where | hard | soft | decision deriving DecidableEq
noncomputable def value (root:Fin N)(j:Fin K)(bits:Edge N→Bool):Target→ℕ
  | .hard=>hardCount root j (raw bits)
  | .soft=>countCNF root (positivePins j bits)
  | .decision=>(decide (0<countCNF root (positivePins j bits))).toNat

def paint (A:Finset (Edge N))(e:Fin N×Fin N):Bool:=CopyCuts.color (K:=1) (fun (_:Unit) i _=>decide (i∉A)) (fun _=>0) () e

theorem paint_balanced (A:Finset (Edge N))(ok:DNNF.Balanced (Fintype.card (Edge N)) A):Balanced (paint A):=by
  let colour:=fun (_:Unit) (i:Edge N) (_:Fin 1)=>decide (i∉A)
  let eq(c:Bool):↥(colors (paint A) c)≃{e:Edge N//decide (e∉A)=c}:=colorsEquiv colour (fun _=>0) () c
  have mass(c:Bool):(colors (paint A) c).card=Fintype.card {e:Edge N//decide (e∉A)=c}:=
    (Fintype.card_coe _).symm.trans (Fintype.card_congr (eq c))
  intro c
  rw [←edge_card,mass]
  cases c with
  | false=>
    let e:{i:Edge N//decide (i∉A)=false}≃A:=Equiv.subtypeEquivRight (fun _=>by simp)
    rw [Fintype.card_congr e,Fintype.card_coe];exact ok.1
  | true=>
    let e:{i:Edge N//decide (i∉A)=true}≃(↥Aᶜ):=Equiv.subtypeEquivRight (fun _=>by simp)
    rw [Fintype.card_congr e,Fintype.card_coe,card_compl]
    have hi:=ok.2;have le_:=card_le_univ A;omega

variable {k:ℕ}(T:Blocks (Fin k) (Fin N))(C:Fin N×Fin N→Bool)(root:Fin N)(j:Fin K)
theorem filled (x y:Fin k→Bool):fill C (sideBits T C false x) (sideBits T C true y)=graph T C x y:=funext (fun e=>(halves T C x y e).symm)

theorem onPhysical (t:Target)(x y:Fin k→Bool)(large:2≤N):
    value root j (fill C (sideBits T C false x) (sideBits T C true y)) t=
    match t with | .hard=>hardCount root j (table T C x y) | .soft=>countCNF root (ports T C j x y)
                 | .decision=>(decide (0<countCNF root (ports T C j x y))).toNat:=by
  rw [filled];cases t with
  | hard=>apply congrArg (hardCount root j);funext u v;unfold raw;split
          next=>rfl
          next same=>simp only [not_not] at same;subst v;exact (noLoop T C x y u large).symm
  | soft=>rfl
  | decision=>rfl

noncomputable def restricted {F:Type} [Field F](t:Target):Matrix (Fin k→Bool) (Fin k→Bool) F:=
  fun x y=>(value root j (fill C (sideBits T C false x) (sideBits T C true y)) t:ℕ)

theorem grid (large:2≤N)(bal:Balanced C):
    ∃(fit:4*quota N≤N)(σ:Equiv.Perm (Fin N)),∀(F:Type)[Field F](t:Target),
      (restricted (F:=F) (ring fit σ) C root j t).rank=2^quota N:=by
  obtain ⟨fit,σ,_,hard,_,rank,_⟩:=PermissionBalancedMinor.original C root j large bal
  let S:=ring fit σ
  refine ⟨fit,σ,?_⟩;intro F _ t
  cases t with
  | hard=>
    have eq:restricted (F:=F) S C root j .hard=1:=by
      ext x y;change (value root j _ .hard:F)=_
      rw [onPhysical S C root j .hard x y large,hard,Matrix.one_apply]
      by_cases same:x=y <;> simp [same]
    rw [eq,Matrix.rank_one];simp
  | soft=>have eq:restricted (F:=F) S C root j .soft=(Int.castRingHom F).mapMatrix (matrix S C root j false):=by
            ext x y;change (value root j _ .soft:F)=_
            rw [onPhysical S C root j .soft x y large];simp [matrix,Matrix.map_apply,PermissionFourDeterminant.sample]
          rw [eq];exact rank F false
  | decision=>have eq:restricted (F:=F) S C root j .decision=(Int.castRingHom F).mapMatrix (matrix S C root j true):=by
                ext x y;change (value root j _ .decision:F)=_
                rw [onPhysical S C root j .decision x y large];simp [matrix,Matrix.map_apply,PermissionFourDeterminant.sample]
              rw [eq];exact rank F true

theorem tree (root:Fin N)(j:Fin K)(large:2≤N)(T:NormalBarrier.Delivery.Tree (Edge N))
    (unique:T.separate)(all:T.scope=univ):
    ∃A,T.Displays A ∧ ∃(fit:4*quota N≤N)(σ:Equiv.Perm (Fin N)),∀(F:Type)[Field F](t:Target),
      (restricted (F:=F) (ring fit σ) (paint A) root j t).rank=2^quota N:=by
  have many:2≤Fintype.card (Edge N):=by
    rw [edge_card];have h:1≤N-1:=by omega
    exact (show 2=2*1 by decide) ▸ Nat.mul_le_mul large h
  obtain ⟨A,display,bal⟩:=T.balanced_edge unique all many
  exact ⟨A,display,grid (paint A) root j large (paint_balanced A bal)⟩

#print axioms paint_balanced
#print axioms grid
#print axioms tree
end Paper7.PermissionBalancedCut
