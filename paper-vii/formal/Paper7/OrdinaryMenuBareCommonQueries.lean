import Paper7.OrdinaryMenuPermissionLinearSeats
import Paper7.OrdinaryMenuSmallPhysicalDigits

/-! For every two permission words of the same original order, any supplied active linear layouts have identical named physical seats, marker signs, record dimensions, retained points, probe counts, basis degree and high-bit clocks. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.PermissionRaw.PublicQueries
open OrdinaryMenuPublic OrdinaryMenuPublic.LiteralFiles LiteralFiles.Layout FiniteRoot.PhysicalDigits

theorem threshold : minimum 3=SourceSchedule.cutoff 0:=by
  have clog4:Nat.clog 2 (3+1)=2:=Nat.clog_pow 2 2 (by decide)
  simp only [minimum,SourceSchedule.cutoff,clog4,Nat.zero_add,Nat.clog_one_right]
  omega

theorem ready (l:Layout):minimum 3≤lam l.p:=
  threshold.le.trans (FiniteRoot.geometry_threshold l.p l.pos)

private theorem layout_eq {l m:Layout} (same:l.p=m.p):l=m:=by
  cases l
  cases m
  cases same
  rfl

theorem seats (j z:Job) (order:j.d=z.d) (l m:Layout)
    (left:l.p=formula j) (right:m.p=formula z):
    wireBank l=wireBank m ∧ Shape.wires l.p=Shape.wires m.p ∧ Shape.forcedWord l.p=Shape.forcedWord m.p:=by
  have a:SourceSchedule.cutoff 3≤lam (formula j):=left ▸ (Nat.le_max_left _ _).trans (ready l)
  have b:SourceSchedule.cutoff 3≤lam (formula z):=right ▸ (Nat.le_max_left _ _).trans (ready m)
  have l_eq:l=linearLayout j a:=layout_eq left
  have m_eq:m=linearLayout z b:=layout_eq right
  have fixed_:=fixed_layout j z order a b
  exact ⟨(congrArg wireBank l_eq).trans (fixed_.1.trans (congrArg wireBank m_eq).symm),
    (congrArg Shape.wires left).trans (fixed_.2.1.trans (congrArg Shape.wires right).symm),
    (congrArg Shape.forcedWord left).trans (fixed_.2.2.trans (congrArg Shape.forcedWord right).symm)⟩

private def clockShape (s M a n:ℕ):FiniteRoot.Shape:=
  ⟨s,M,a,NativePrinted.levels (Nat.clog 2 s) 0,n+1,M/16⟩

theorem address_shape (j z:Job) (order:j.d=z.d) (l m:Layout)
    (left:l.p=formula j) (right:m.p=formula z):signedShape l=signedShape m:=by
  have bank:wireBank l=wireBank m:=(seats j z order l m left right).1
  have mass:l.M=m.M:=by simpa only [wireBank,List.length_ofFn] using congrArg List.length bank
  have pre:=shape j z order
  have n:l.p.n=m.p.n:=(congrArg (fun v:Formula=>v.n) left).trans (pre.1.trans (congrArg (fun v:Formula=>v.n) right).symm)
  have rows:Shape.table l.p=Shape.table m.p:=(congrArg Shape.table left).trans (pre.2.trans (congrArg Shape.table right).symm)
  have clauses:l.p.m=m.p.m:=by simpa only [Shape.table,List.length_map] using congrArg List.length rows
  have old:s0 l.p=s0 m.p:=congrArg₂ Nat.add n clauses
  have occ:length_ l.p=length_ m.p:=(Shape.kept_length l.p).trans
    ((congrArg (fun v=>(Shape.retained v).length) rows).trans (Shape.kept_length m.p).symm)
  have wires:M0 l.p=M0 m.p:=congrArg (fun x:ℕ=>x*2) occ
  have records:l.variables_=m.variables_:=by
    have h:=balance l
    have h':=balance m
    omega
  have level:lam l.p=lam m.p:=(congrArg lam left).trans ((clock j z order).trans (congrArg lam right).symm)
  have dim:l.a=m.a:=congrArg (fun k:ℕ=>2*(k/131072)) level
  change clockShape l.variables_ l.M l.a l.p.n=clockShape m.variables_ m.M m.a m.p.n
  rw [records,mass,dim,n]

#print axioms threshold
#print axioms ready
#print axioms seats
#print axioms address_shape
end Paper7.OrdinaryMenuDiagonal.PermissionRaw.PublicQueries
