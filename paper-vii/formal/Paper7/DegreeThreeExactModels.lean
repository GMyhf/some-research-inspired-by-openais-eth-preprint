import Paper7.DegreeThreeExactNames

/-! The full target truth assignment, including every slack and declared
complement, is uniquely determined by the original assignment. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.ExactGate
variable {n m:ℕ}

def decode (y:Name n m→Bool) (i:Fin n):Bool:=y (lit i true)

theorem local_test (A:Signed n m) (y:Name n m→Bool) (c:Fin m) (u v w:Bool)
    (h0:y (arg (A c 0) true)=u) (h1:y (arg (A c 1) true)=v) (h2:y (arg (A c 2) false)=(!w)):
    (∀k:Fin 4,one (y (localRow A c k 0)) (y (localRow A c k 1)) (y (localRow A c k 2)))↔
       legal u v w (fun j=>y (gate_ c j)):=by
  constructor
  · intro h;exact ⟨h0 ▸ h 0,h1 ▸ h 1,h 2,h2 ▸ h 3⟩
  · rintro ⟨p,q,r,s⟩ k;fin_cases k
    · change one (y (arg (A c 0) true)) _ _;rw [h0];exact p
    · change one (y (arg (A c 1) true)) _ _;rw [h1];exact q
    · exact r
    · change one _ (y (arg (A c 2) false)) _;rw [h2];exact s

theorem filled (A:Signed n m) (x:Fin n→Bool) (yes:Good A x):valid A (fill A x):=by
  rintro ((k|v)|⟨c,k⟩)
  · exact (constant_ true false).mpr ⟨rfl,rfl⟩
  · exact (negation (x v) (!(x v))).mpr rfl
  · let t:=fun j=>bit x (A c j)
    have parts:=local_test A (fill A x) c (t 0) (t 1) (t 2) (argument A x _ true) (argument A x _ true) (argument A x _ false)
    exact parts.mpr ((unique ..).mpr ⟨yes c,rfl⟩) k

theorem recovered (A:Signed n m) (y:Name n m→Bool) (p:valid A y):
    Good A (decode y) ∧ fill A (decode y)=y:=by
  obtain ⟨truth,falsehood⟩:=(constant_ (y T) (y F)).mp (p (.inl (.inl 0)))
  have neg (v:Fin n):y (lit v false)=!(decode y v):=by
    apply (negation ..).mp
    have h:=p (.inl (.inr v))
    change one (decode y v) (y (lit v false)) (y F) at h
    rwa [falsehood] at h
  have read (u:Option (Fin n×Bool)) (b:Bool):y (arg u b)=if b then bit (decode y) u else !(bit (decode y) u):=by
    rcases u with _|⟨v,t⟩
    · cases b <;>first |exact truth|exact falsehood
    · cases b <;>cases t <;>simp [arg,bit,neg,decode]
  have unit (c:Fin m):(bit (decode y) (A c 0)||bit (decode y) (A c 1)||bit (decode y) (A c 2))=true ∧
      (fun j=>y (gate_ c j))=bitsAt A (decode y) c:=by
    apply (unique ..).mp
    apply (local_test A y c _ _ _ (read _ true) (read _ true) (read _ false)).mp
    intro k;exact p (.inr (c,k))
  refine ⟨fun c=>(unit c).1,?_⟩
  funext i;rcases i with (k|⟨v,k⟩)|⟨c,k⟩
  · fin_cases k
    · exact falsehood.symm
    · exact truth.symm
  · fin_cases k
    · exact (neg v).symm
    · rfl
  · exact (congrFun (unit c).2 k).symm

def models (A:Signed n m):{x//Good A x}≃(table A).Models where
  toFun x:=⟨(fill A x.val)∘nameCode.symm,(coded A _).mpr (by simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using filled A x.val x.property)⟩
  invFun z:=⟨decode (z.val∘nameCode),(recovered A _ ((coded A _).mp z.property)).1⟩
  left_inv x:=by apply Subtype.ext;funext v;change fill A x.val (nameCode.symm (nameCode (lit v true)))=x.val v;rw [Equiv.symm_apply_apply];rfl
  right_inv z:=by
    apply Subtype.ext;funext j
    have h:=congrFun (recovered A _ ((coded A _).mp z.property)).2 (nameCode.symm j)
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h

def original {n:ℕ} (F:DefinitionalCNF.CNF (Fin n)) (short:∀c∈F,c.length≤3):
    {x//DefinitionalCNF.Holds F x}≃(table (source F)).Models:=
  (Equiv.subtypeEquivRight (fun x=>(holds F short x).symm)).trans (models (source F))

end Paper7.DegreeThreeHamiltonian.ExactGate
#print axioms Paper7.DegreeThreeHamiltonian.ExactGate.models
#print axioms Paper7.DegreeThreeHamiltonian.ExactGate.original
