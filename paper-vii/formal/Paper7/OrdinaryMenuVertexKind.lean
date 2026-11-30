import Paper7.OrdinaryMenuVertexCodes
import Paper7.OrdinaryMenuScopeLogic

/-! Read the original type of a row from its public ordinal. After the
original variable and clause banks, the two unary rows in each appended
component are indexed in free, signed-clause order. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Layout
open SourceSeats SourceHost SourceFormula SourceFilling MarkerHost NativeDfsControl NativeDfsControl.Files
open NativeValueOracle WordClass.Physical MainUniform.Numbers OrdinaryMenuProbe
open scoped Classical
attribute [local irreducible] Prints Computes

theorem kind_address(q:Layout)(v:q.graph.V):q.kind v=byID q.p.n (s0 q.p) ((variableOrder q).name.symm v).val:=by
  rcases v with ((j|j)|⟨u,b⟩)|⟨u,b⟩
  · change Kind.copy=byID _ _ j.val
    rw [byID,if_pos j.isLt]
  · change Kind.clause=byID _ _ (q.p.n+j.val)
    rw [byID,if_neg (by omega),if_pos (show q.p.n+j.val<s0 q.p from Nat.add_lt_add_left j.isLt q.p.n)]
  · let i:=((fill q.p).added.name.symm u).val
    have idx:((variableOrder q).name.symm (.inl (.inr (u,b)))).val=s0 q.p+(b.toNat+2*i):=by
      rw [Order.inLeft,Order.inRight,Order.prodBit];rfl
    rw [idx];change (if b then Kind.clause else .free)=_
    have lo:q.p.n≤s0 q.p:=Nat.le_add_right _ _
    cases b <;>simp only [Bool.toNat_false,Bool.toNat_true,if_true] <;>
      unfold byID <;> split_ifs <;> first|rfl|omega
  · let i:=(q.markedNames.name.symm u).val
    have idx:((variableOrder q).name.symm (.inr (u,b))).val=s0 q.p+q.fresh*2+(b.toNat+2*i):=by
      rw [Order.inRight,Order.prodBit];rfl
    rw [idx];change (if b then Kind.clause else .free)=_
    have lo:q.p.n≤s0 q.p:=Nat.le_add_right _ _
    cases b <;>simp only [Bool.toNat_false,Bool.toNat_true,if_true] <;>
      unfold byID <;> split_ifs <;> first|rfl|omega

namespace Native.Scopes
def tag(p:Sites true):Kind:=p.1.l.kind (p.1.q.lefts p.2)
theorem actual_tag(p:Sites true):tag p=byID p.1.l.p.n (s0 p.1.l.p) p.2.val:=by
  rw [tag,kind_address];exact congrArg (byID _ _ ∘ Fin.val) ((variableOrder p.1.l).name.symm_apply_apply p.2)
theorem copy_flag:Flag (s true) (fun p=>decide (tag p=.copy)):=by
  let acc:=copy (s true);let f:=fun p:Sites true=>p.1.l.p
  let n:=acc.first.first.then_ (n_.reindex f)
  apply (Capped.totalize (lt_ acc.second.computes n.computes)).congr
  intro p
  change [decide (p.2.val<p.1.l.p.n)]=[decide (tag p=Kind.copy)]
  rw [actual_tag]
  exact copyCode _ _ _
theorem clause_flag:Flag (s true) (fun p=>decide (tag p=.clause)):=by
  let acc:=copy (s true);let f:=fun p:Sites true=>p.1.l.p
  let n:=acc.first.first.then_ (n_.reindex f);let o:=acc.first.first.then_ (old_size.reindex f)
  let sub:=minus acc.second.computes o.computes
  let rem:=rem_ sub (const (s true) 2) (fun _=>by decide)
  let tail_:=Capped.totalize (equals rem (const (s true) 1))
  let inner:=NativeDfsLeaf.MaskFile.choose (Capped.totalize (lt_ acc.second.computes o.computes)) (constant (s true) [true]) tail_
  apply (NativeDfsLeaf.MaskFile.choose (Capped.totalize (lt_ acc.second.computes n.computes)) (constant (s true) [false]) inner).congr
  intro p
  change _=[decide (tag p=Kind.clause)]
  rw [actual_tag]
  exact clauseCode _ _ _
end Native.Scopes
end Paper7.OrdinaryMenuPublic.LiteralFiles.Layout
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.kind_address
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.Native.Scopes.clause_flag
