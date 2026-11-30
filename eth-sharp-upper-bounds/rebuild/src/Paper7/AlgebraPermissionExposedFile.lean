import Paper7.AlgebraPermissionExposedGeometry
import Paper7.AlgebraPermissionUniversalLiteralPadding

/-! The public positive and negative filling rows are ordinary signed
one-literal clauses. Their old hard contraction, row count and the
source logarithm are all those of the actual extended file. -/
namespace Paper7.PermissionExposedFile
open DefinitionalCNF CNFCloning SourceFormula NativeNetwork ExposedOrdinary SourceSeats ExposureSeats PermissionExposedGeometry
open scoped BigOperators Classical
attribute [local instance] Classical.propDecidable
variable {V U:Type} [Fintype U] (G:CNF V) (pol:U→Bool)
noncomputable def singles:CNF (V⊕U):=List.ofFn (fun j:Fin (Fintype.card U)=>
  let u:U:=(Fintype.equivFin U).symm j
  [(Sum.inr u,pol u)])
noncomputable def file:CNF (V⊕U):=rename Sum.inl G++singles pol

theorem holds (x:V⊕U→Bool):Holds (file G pol) x ↔ Holds G (x∘Sum.inl) ∧ ∀u:U,x (.inr u)=pol u:=by
  rw [file,holds_append,holds_rename];apply and_congr_right;intro _
  constructor
  · intro hx u
    have mem:[(Sum.inr u,pol u)]∈singles (V:=V) pol:=
      List.mem_ofFn.mpr ⟨Fintype.equivFin U u,by simp⟩
    have ok:=hx _ mem
    cases hu:x (.inr u) <;> cases h:pol u <;> simp_all [clauseValue,literalValue]
  · intro hx c mem;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp mem
    simp [clauseValue,literalValue,hx]

noncomputable def models:{z:V⊕U→Bool // Holds (file G pol) z}≃{z:V→Bool // Holds G z} where
  toFun z:=⟨z.val∘Sum.inl,((holds G pol z.val).mp z.property).1⟩
  invFun z:=⟨Sum.elim z.val pol,(holds G pol _).mpr ⟨z.property,fun _=>rfl⟩⟩
  left_inv z:=by apply Subtype.ext;funext j;cases j with
                 | inl v=>rfl
                 | inr u=>exact (((holds G pol z.val).mp z.property).2 u).symm
  right_inv _:=rfl

theorem hard [Fintype V] (R:Type) [CommRing R]:
    contraction (network (sideOwner G) (physicalTable G (fun _ _=>(1:R))) pol)=
    (Fintype.card {x:V⊕U→Bool // Holds (file G pol) x}:R):=by
  rw [ExposedOrdinary.original];change SourceHost.original (sideOwner G) _=_
  rw [tensor_value,CNFPortNetwork.models_sum,Fintype.card_congr (models G pol)];simp

theorem size [Fintype V]:Fintype.card (V⊕U)+(file G pol).length=s G+2*Fintype.card U:=by
  simp [file,singles,rename,s];omega

theorem width (h:∀c∈G,c.length≤3):∀c∈file G pol,c.length≤3:=by
  intro c hc;rcases List.mem_append.mp hc with old|new_
  · rcases List.mem_map.mp old with ⟨D,hd,rfl⟩;simpa using h D hd
  · obtain ⟨i,rfl⟩:=List.mem_ofFn.mp new_;exact (by decide:1≤3)

variable [Fintype V] (geo:Geometry G)
theorem padding:2*Fintype.card (Units geo.slot)+m G=Fintype.card (Seat (k G+2) 64 (b G)):=by
  have eq:=Fintype.card_congr (positions geo.slot geo.good)
  change Fintype.card ((Position G×Bool)⊕(Units geo.slot×Bool))=_ at eq
  unfold m
  simp only [ExposureSeats.Units,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool] at eq ⊢
  omega

theorem logarithm (σ:Units geo.slot→Bool):
    Nat.clog 2 (Fintype.card (V⊕Units geo.slot)+(file G σ).length)=PermissionUniversalLinearSize.exp (s G) (m G):=by
  rw [size,←source_log G];congr 1;have:=padding G geo;omega

#print axioms models
#print axioms hard
#print axioms logarithm
end Paper7.PermissionExposedFile
