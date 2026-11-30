import Paper7.MainUniformCloneCycle

/-! The original clauses use one fresh variable per literal position.
Each physical variable has exactly one incoming and one outgoing link,
including a self-link at every unused declared name. -/
noncomputable section
namespace Paper7.MainUniform.CloneIncidence
open ScheduledLeaf MarkedIncidence NativeDfsControl NativeDfsControl.Files Numbers Labels
open scoped BigOperators
structure Plain where
  V : ℕ
  F : ℕ
  I : ℕ
  m : ℕ
  var : Fin I→Fin V
  fac : Fin I→Fin F
  sign : Fin I→Bool
  pin : Fin V→Bool→Option (Fin m)
  width : ∀f,Fintype.card {i:Fin I // fac i=f}≤3
namespace Plain
def dims (p:Plain):Fin 4→ℕ:=![p.V,p.F,p.I,p.m]
def record (p:Plain) (v:Fin p.V):Word:=pair (entry (p.pin v false)) (entry (p.pin v true))
def file (p:Plain):Word:=pair (tuple p.dims) (pair
    (pair (bank p.V p.I (expand (fun i=>(p.var i).val))) (bank p.F p.I (expand (fun i=>(p.fac i).val))))
    (pair (List.ofFn p.sign) (Records.serial (List.ofFn p.record))))
def N (p:Plain):ℕ:=p.V+p.I
def clauses (p:Plain):ℕ:=p.F+p.N
def sites (p:Plain):ℕ:=p.I+(p.N+p.N)
abbrev Name (p:Plain):=Fin p.V⊕Fin p.I
abbrev Row (p:Plain):=Fin p.F⊕Fin p.N
abbrev Port (p:Plain):=Fin p.I⊕(Fin p.N⊕Fin p.N)
def address (p:Plain):p.Name≃Fin p.N:=finSumFinEquiv
def factor (p:Plain):p.Row≃Fin p.clauses:=finSumFinEquiv
def position (p:Plain):p.Port≃Fin p.sites:=(Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
def orbit (p:Plain):Equiv.Perm (Fin p.N):=(p.address.symm.trans (CloneCycle.stage p.var p.I)).trans p.address
def vAt (p:Plain):p.Port→Fin p.N:=Sum.elim (fun i=>p.address (.inr i)) (Sum.elim id p.orbit)
def fAt (p:Plain):p.Port→Fin p.clauses:=Sum.elim (fun i=>p.factor (.inl (p.fac i))) (Sum.elim (fun j=>p.factor (.inr j)) (fun j=>p.factor (.inr j)))
def sAt (p:Plain):p.Port→Bool:=Sum.elim p.sign (Sum.elim (fun _=>false) (fun _=>true))
def marker (p:Plain) (u:Fin p.N) (bit:Bool):Option (Fin p.m):=(p.address.symm u).elim (fun v=>p.pin v bit) (fun _=>none)
def fiber {X Y:Type} [Fintype X] [DecidableEq Y] (f:X→Y) (y:Y):ℕ:=Fintype.card {i:X // f i=y}
theorem transfer {X Y Z:Type} [Fintype X] [Fintype Y] [DecidableEq Z] (e:X≃Y) (f:Y→Z) (z:Z):fiber (f∘e) z=fiber f z:=
  Fintype.card_congr (e.subtypeEquiv (fun _=>Iff.rfl))
theorem branches {X Y Z:Type} [Fintype X] [Fintype Y] [DecidableEq Z] (f:X→Z) (g:Y→Z) (z:Z):
    fiber (Sum.elim f g) z=fiber f z+fiber g z:=by
  classical
  simp only [fiber,Fintype.card_subtype,Finset.card_filter,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
theorem once {X Y:Type} [Fintype X] [DecidableEq Y] (f:X→Y) (inj:Function.Injective f) (y:Y):fiber f y≤1:=by
  letI:Subsingleton {x:X // f x=y}:=⟨fun a b=>Subtype.ext (inj (a.property.trans b.property.symm))⟩
  exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
theorem vbound (p:Plain) (u:Fin p.N):fiber (p.vAt∘p.position.symm) u≤3:=by
  rw [transfer,vAt,branches,branches]
  have a:=once (fun i:Fin p.I=>p.address (.inr i)) (p.address.injective.comp Sum.inr_injective) u
  have b:=once (id:Fin p.N→Fin p.N) Function.injective_id u;have c:=once p.orbit p.orbit.injective u;omega
theorem fbound (p:Plain) (u:Fin p.clauses):fiber (p.fAt∘p.position.symm) u≤3:=by
  obtain ⟨y,rfl⟩:=p.factor.surjective u
  rw [transfer,fAt,branches,branches]
  cases y with
  | inl f=>
    have main:fiber (fun i=>p.factor (.inl (p.fac i))) (p.factor (.inl f))=fiber p.fac f:=by simp [fiber,p.factor.injective.eq_iff]
    have zero:fiber (fun j:Fin p.N=>p.factor (.inr j)) (p.factor (.inl f))=0:=by simp [fiber,p.factor.injective.eq_iff]
    simp only [main,zero,Nat.add_zero];exact p.width f
  | inr j=>
    have zero:fiber (fun i=>p.factor (.inl (p.fac i))) (p.factor (.inr j))=0:=by simp [fiber,p.factor.injective.eq_iff]
    have one:=once (fun q:Fin p.N=>p.factor (.inr q)) (p.factor.injective.comp Sum.inr_injective) (p.factor (.inr j))
    rw [zero];omega

def clone (p:Plain):Formula:=
  {V:=p.N,F:=p.clauses,I:=p.sites,m:=p.m,var:=p.vAt∘p.position.symm,fac:=p.fAt∘p.position.symm,sign:=p.sAt∘p.position.symm,pin:=p.marker,
   var_degree:=p.vbound,clauses:=p.fbound,cover:=by change p.N≤p.I+(p.N+p.N);omega}

end Plain
end Paper7.MainUniform.CloneIncidence
#print axioms Paper7.MainUniform.CloneIncidence.Plain.clone
