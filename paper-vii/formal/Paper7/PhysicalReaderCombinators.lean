import Paper7.WeightedRawParser

/-! Instrumented prefix readers. A zero-bit singleton field still pays its
control step. All costs include the actual suffix scans of list readers. -/
namespace Paper7.PhysicalReader
open BitStream WeightedRaw.Reader

def Bound {A:Type} (c:Codec A) (r:Tape→Run A) (C:ℕ) : Prop :=
  ∀N a tail,c.size a+tail.length≤N →
    ∃t,r (c.put a tail)=(some (a,tail),t) ∧ t≤C*(c.size a+1)*(N+1)

theorem fromWithin {A:Type} (c:Codec A) (r:Tape→Run A) (C:ℕ)
    (h:Within c r C) : Bound c r C := by
  intro N a tail cap
  obtain ⟨t,ht,hb⟩:=h N a tail cap
  exact ⟨t,ht,hb.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _)))⟩

def unit (xs:Tape) : Run Unit := (some ((),xs),1)
theorem unit_bound : Bound Codec.unit unit 1 := by
  intro N a tail _;cases a
  exact ⟨1,rfl,by simp [Codec.unit]⟩

theorem bit_bound : Bound Codec.flag bit 1 := by
  intro N b tail _
  exact ⟨1,rfl,by change 1≤1*(1+1)*(N+1);omega⟩

def addr (n:ℕ) (xs:Tape) : Run (Fin n) :=
  bind (binary (addressWidth n) xs) (fun a tail=>if h:a<n then (some (⟨a,h⟩,tail),1) else (none,1))

theorem addr_bound (n:ℕ) : Bound (address n) (addr n) 5 := by
  intro N a tail _
  have h:a.val<2^addressWidth n:=a.isLt.trans_le (Nat.le_pow_clog (by decide) _)
  refine ⟨4*addressWidth n+3,?_,?_⟩
  · simp [addr,address,binary_ok _ _ h,WeightedRaw.Reader.bind,a.isLt]
  · change 4*addressWidth n+3≤5*(addressWidth n+1)*(N+1)
    nlinarith

theorem header_bound : Bound BitStream.header WeightedRaw.Reader.header 4 := by
  intro N a tail _
  refine ⟨_,header_ok a tail,?_⟩
  change 7*addressWidth (a+1)+3≤4*(2*addressWidth (a+1)+1+1)*(N+1)
  nlinarith

def via {A B:Type} (r:Tape→Run B) (e:A≃B) (xs:Tape) : Run A := map (r xs) e.symm

theorem via_bound {A B:Type} (c:Codec B) (r:Tape→Run B) (C:ℕ) (e:A≃B)
    (h:Bound c r C) : Bound (c.via e) (via r e) (C+1) := by
  intro N a tail cap
  obtain ⟨t,ht,hb⟩:=h N (e a) tail cap
  refine ⟨t+1,?_,?_⟩
  · simp [via,Codec.via,ht,map]
  · change t+1≤(C+1)*(c.size (e a)+1)*(N+1)
    nlinarith

def pair {A B:Type} (r:Tape→Run A) (s:Tape→Run B) (xs:Tape) : Run (A×B) :=
  bind (r xs) (fun a rest=>map (s rest) (fun b=>(a,b)))

theorem pair_bound {A B:Type} (a:Codec A) (b:Codec B) (r:Tape→Run A) (s:Tape→Run B)
    (C D:ℕ) (hr:Bound a r C) (hs:Bound b s D) : Bound (a.pair b) (pair r s) (C+D+2) := by
  intro N z tail cap
  have ca:a.size z.1+(b.put z.2 tail).length≤N:=by
    rw [Codec.length_put];change a.size z.1+b.size z.2+tail.length≤N at cap;omega
  have cb:b.size z.2+tail.length≤N:=by change a.size z.1+b.size z.2+tail.length≤N at cap;omega
  obtain ⟨u,hu,bu⟩:=hr N z.1 (b.put z.2 tail) ca
  obtain ⟨v,hv,bv⟩:=hs N z.2 tail cb
  refine ⟨u+v+2,?_,?_⟩
  · simp only [Codec.pair,pair,hu,WeightedRaw.Reader.bind,hv,map,Option.map_some];congr 1
  · change u+v+2≤(C+D+2)*(a.size z.1+b.size z.2+1)*(N+1)
    have u':u≤C*(a.size z.1+b.size z.2+1)*(N+1):=
      bu.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
    have v':v≤D*(a.size z.1+b.size z.2+1)*(N+1):=
      bv.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
    nlinarith

def either {A B:Type} (r:Tape→Run A) (s:Tape→Run B) (xs:Tape) : Run (A⊕B) :=
  bind (bit xs) (fun tag rest=>if tag then map (s rest) Sum.inr else map (r rest) Sum.inl)

theorem either_bound {A B:Type} (a:Codec A) (b:Codec B) (r:Tape→Run A) (s:Tape→Run B)
    (C D:ℕ) (hr:Bound a r C) (hs:Bound b s D) : Bound (a.either b) (either r s) (C+D+3) := by
  intro N z tail cap
  cases z with
  | inl x=>
    have c:a.size x+tail.length≤N:=by change a.size x+1+tail.length≤N at cap;omega
    obtain ⟨u,hu,bu⟩:=hr N x tail c
    refine ⟨u+3,?_,?_⟩
    · simp only [Codec.either,either,bit,WeightedRaw.Reader.bind,Bool.false_eq_true,if_false,hu,map,Option.map_some];congr 1;omega
    · change u+3≤(C+D+3)*(a.size x+1+1)*(N+1)
      have b':u≤C*(a.size x+2)*(N+1):=bu.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
      calc
        u+3≤C*(a.size x+2)*(N+1)+3*((a.size x+2)*(N+1)):=
          Nat.add_le_add b' (Nat.le_mul_of_pos_right _ (by positivity))
        _=(C+3)*(a.size x+2)*(N+1):=by ring
        _≤(C+D+3)*(a.size x+2)*(N+1):=Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  | inr x=>
    have c:b.size x+tail.length≤N:=by change b.size x+1+tail.length≤N at cap;omega
    obtain ⟨u,hu,bu⟩:=hs N x tail c
    refine ⟨u+3,?_,?_⟩
    · simp only [Codec.either,either,bit,WeightedRaw.Reader.bind,if_true,hu,map,Option.map_some];congr 1;omega
    · change u+3≤(C+D+3)*(b.size x+1+1)*(N+1)
      have b':u≤D*(b.size x+2)*(N+1):=bu.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
      calc
        u+3≤D*(b.size x+2)*(N+1)+3*((b.size x+2)*(N+1)):=
          Nat.add_le_add b' (Nat.le_mul_of_pos_right _ (by positivity))
        _=(D+3)*(b.size x+2)*(N+1):=by ring
        _≤(C+D+3)*(b.size x+2)*(N+1):=Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

def sigma {A:Type} {B:A→Type} (r:Tape→Run A) (s:∀a,Tape→Run (B a)) (xs:Tape) : Run (Sigma B) :=
  bind (r xs) (fun a rest=>map (s a rest) (fun b=>(⟨a,b⟩:Sigma B)))

theorem sigma_bound {A:Type} {B:A→Type} (a:Codec A) (b:∀a,Codec (B a))
    (r:Tape→Run A) (s:∀a,Tape→Run (B a)) (C D:ℕ)
    (hr:Bound a r C) (hs:∀a,Bound (b a) (s a) D) :
    Bound (a.sigma b) (sigma r s) (C+D+2) := by
  intro N z tail cap
  have ca:a.size z.1+((b z.1).put z.2 tail).length≤N:=by
    rw [Codec.length_put];change a.size z.1+(b z.1).size z.2+tail.length≤N at cap;omega
  have cb:(b z.1).size z.2+tail.length≤N:=by change a.size z.1+(b z.1).size z.2+tail.length≤N at cap;omega
  obtain ⟨u,hu,bu⟩:=hr N z.1 ((b z.1).put z.2 tail) ca
  obtain ⟨v,hv,bv⟩:=hs z.1 N z.2 tail cb
  refine ⟨u+v+2,?_,?_⟩
  · simp only [Codec.sigma,sigma,hu,WeightedRaw.Reader.bind,hv,map,Option.map_some];congr 1
  · change u+v+2≤(C+D+2)*(a.size z.1+(b z.1).size z.2+1)*(N+1)
    have u':u≤C*(a.size z.1+(b z.1).size z.2+1)*(N+1):=
      bu.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
    have v':v≤D*(a.size z.1+(b z.1).size z.2+1)*(N+1):=
      bv.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
    nlinarith

theorem tape_bound : Bound (sequence Codec.flag) (WeightedRaw.Reader.sequence bit) 4 := by
  apply fromWithin
  apply sequence_good _ _ 1
  apply good_within
  intro b tail;exact ⟨1,rfl,le_rfl⟩
end Paper7.PhysicalReader
#print axioms Paper7.PhysicalReader.pair_bound
#print axioms Paper7.PhysicalReader.sigma_bound
