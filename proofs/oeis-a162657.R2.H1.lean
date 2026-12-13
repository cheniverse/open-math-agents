import OMAReductions.R_oeis_a162657_R2

/-!
# All 5-smooth denominators of sigma(m)/m

Credit: @cheniverse with GPT-6.3 Astra (Codex).

Use S(p,g) = 1 + p + ... + p^(g-1). A certificate row takes three
initial lengths and an auxiliary integer Z coprime to 30. The product
of the three initial sums and sigma(Z) pays for Z and for the shifts
of the three exponents. Extending one of the lengths by a factor may
introduce extra powers of the other two primes. A block fixes the first
length before selecting the row, so these two valuations can be added
to the desired exponents. The other extensions introduce no new factors
of 30. Two nested finite covers certify that the construction applies
for every triple of natural exponents, including zero.
-/

namespace A162657
open ArithmeticFunction

def Realized (n : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/78bdd3a49ef377d09f6757d5b250831fd847fc37/reductions/oeis-a162657.R1.lean#L157-L182 (via LTS Wiki)
-- Credit: @notswizz for den_of, sum_split and not_dvd_S.
theorem den_of (m n A : ℕ) (hm : 0 < m) (hn : 0 < n)
    (h : (∑ d ∈ m.divisors, d) * n = A * m) (hc : Nat.Coprime A n) :
    (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = n := by
  have e : (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)) = ((A:ℤ):ℚ) / ((n:ℤ):ℚ) := by
    have hm' : (m:ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    have hn' : (n:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have h' : ((∑ d ∈ m.divisors, d : ℕ) : ℚ) * n = A * m := by exact_mod_cast h
    push_cast
    rw [div_eq_div_iff hm' hn']
    push_cast at h'
    linarith
  rw [e]
  have := Rat.den_div_eq_of_coprime (a := (A:ℤ)) (b := (n:ℤ)) (by exact_mod_cast hn)
    (by simpa using hc)
  exact_mod_cast this

theorem sum_split (p k : ℕ) :
    ∑ i ∈ Finset.range (k+1), p^i = 1 + p * ∑ i ∈ Finset.range k, p^i := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ, mul_comm, add_comm]

theorem not_dvd_S (p k : ℕ) (hp : p.Prime) : ¬ p ∣ ∑ i ∈ Finset.range (k+1), p^i := by
  rw [sum_split]
  intro h
  have : p ∣ 1 := (Nat.dvd_add_left (dvd_mul_right p _)).mp h
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

open Finset

theorem geom_block (q x y : ℕ) :
    ∑ i ∈ range (x+y), q^i =
      (∑ i ∈ range x, q^i) + q^x * ∑ i ∈ range y, q^i := by
  rw [sum_range_add, Finset.mul_sum]
  simp only [pow_add]

theorem geom_multiple {q x y : ℕ} (h : x ∣ y) :
    (∑ i ∈ range x, q^i) ∣ ∑ i ∈ range y, q^i := by
  obtain ⟨t,rfl⟩ := h
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,geom_block]
    exact dvd_add ih (dvd_mul_left _ _)

theorem period_divisor {p q d n : ℕ} (hq : q.Prime) (hd : 0 < d)
    (hpp : p ∣ (q^d-1)/(q-1))
    (hsmall : ∀ j : Fin d, j.val ≠ 0 → ¬p ∣ (q^j.val-1)/(q-1))
    (hn : p ∣ ∑ i ∈ range n, q^i) : d ∣ n := by
  have hdv : p ∣ ∑ i ∈ range d, q^i := by rw [Nat.geomSum_eq hq.two_le]; exact hpp
  have hv := hdv.trans (geom_multiple (dvd_mul_right d (n/d)))
  apply Nat.dvd_of_mod_eq_zero
  by_contra he
  apply hsmall ⟨n%d,Nat.mod_lt _ hd⟩ he
  change p ∣ (q^(n%d)-1)/(q-1)
  rw [← Nat.geomSum_eq hq.two_le]
  have hsum : p ∣ ∑ i ∈ range (n%d+d*(n/d)), q^i := by rw [Nat.mod_add_div]; exact hn
  rw [geom_block] at hsum
  exact (Nat.dvd_add_left (hv.mul_left _)).mp hsum

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/78bdd3a49ef377d09f6757d5b250831fd847fc37/reductions/oeis-a162657.R1.H2.R2.lean#L84-L97 (via LTS Wiki)
-- Credit: @ordinarybob for the prime-power factorization lemma.
theorem factor_weight (terms : List (ℕ × ℕ))
    (primes : ∀ t ∈ terms, t.1.Prime)
    (separate : (terms.map (fun t => t.1^t.2)).Pairwise Nat.Coprime) :
    ArithmeticFunction.sigma 1 (terms.map (fun t => t.1^t.2)).prod =
      (terms.map (fun t => (t.1^(t.2+1)-1)/(t.1-1))).prod := by
  induction terms with
  | nil => exact ArithmeticFunction.isMultiplicative_sigma.map_one
  | cons term rest ih =>
    have hp := primes term (by simp)
    have hsep := List.pairwise_cons.mp separate
    have hind := ih (fun t ht => primes t (List.mem_cons_of_mem _ ht)) hsep.2
    simp only [List.map_cons,List.prod_cons]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_list_prod_right_iff.mpr hsep.1),
      ArithmeticFunction.sigma_one_apply_prime_pow hp,Nat.geomSum_eq hp.two_le,hind]

theorem geom_product (x a b : ℕ) :
    ∑ i ∈ range (a*b), x^i = (∑ i ∈ range b, (x^a)^i) * ∑ i ∈ range a, x^i := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, geom_block, ih, sum_range_succ, add_mul, pow_mul]

theorem split_pair {p q r A : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ha : ¬ r ∣ A) : ∃ i j v : ℕ, A = p^i*q^j*v ∧ Nat.Coprime (p*q*r) v := by
  have hn : A ≠ 0 := fun h => ha (h ▸ dvd_zero _)
  obtain ⟨i,y,hy,ey⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  have hy0 : y ≠ 0 := fun h => hy (h ▸ dvd_zero _)
  obtain ⟨j,v,hv,ev⟩ := Nat.exists_eq_pow_mul_and_not_dvd hy0 q hq.ne_one
  have hd : v ∣ y := by rw [ev]; exact dvd_mul_left _ _
  have he : v ∣ A := hd.trans (by rw [ey]; exact dvd_mul_left _ _)
  refine ⟨i,j,v,by rw [ey,ev,mul_assoc],?_⟩
  exact (((hp.coprime_iff_not_dvd.mpr hy).of_dvd_right hd).mul_left
    (hq.coprime_iff_not_dvd.mpr hv)).mul_left ((hr.coprime_iff_not_dvd.mpr ha).of_dvd_right he)

end A162657

/-!
# Certified covers by products of periodic sets

Every bit mask is checked for periodicity before use. A merge takes a union
in one coordinate and intersections in the other two. Coverage follows by
induction on the tree. No external decision procedure is trusted.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
-/

namespace A162657.SmoothProof

def width : ℕ := 3600
def allBits : ℕ := 2^width-1
def Has (v a : ℕ) : Prop := v.testBit (a%width) = true

theorem has_all (a : ℕ) : Has allBits a := by
  unfold Has allBits
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (Nat.mod_lt _ (by decide))

theorem has_no (a : ℕ) : ¬ Has 0 a := by simp [Has]

theorem bit_period {n d z : ℕ} (hd : 0 < d) (eq : z >>> d = z % 2^(n-d))
    (a : ℕ) (ha : a < n) : z.testBit a = z.testBit (a%d) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases hl : a < d
    · rw [Nat.mod_eq_of_lt hl]
    have h : d ≤ a := by omega
    have t : a-d < n-d := by omega
    have e := congrArg (fun x : ℕ => x.testBit (a-d)) eq
    change (z >>> d).testBit (a-d) = (z % 2^(n-d)).testBit (a-d) at e
    rw [Nat.testBit_shiftRight, Nat.add_sub_of_le h, Nat.testBit_mod_two_pow,
      decide_eq_true t,Bool.true_and] at e
    rw [e,ih (a-d) (by omega) (by omega),← Nat.mod_eq_sub_mod h]

/-- Seed residues for one exponent. Each proposed bit is checked on insertion. -/
def seed (g k s : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 =>
    let d := g*k
    let a := (g*t+d-(s+1)%d)%d
    let tail := seed g k s t
    if g ∣ a+1+s ∧ Nat.Coprime ((a+1+s)/g) k then (2^a ||| tail) else tail

theorem seed_sound (g k s a t : ℕ) (h : (seed g k s t).testBit a = true) :
    g ∣ a+1+s ∧ Nat.Coprime ((a+1+s)/g) k := by
  induction t with
  | zero => simp [seed] at h
  | succ t ih =>
    rw [seed] at h
    split_ifs at h with ok
    · rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
      rcases h with he|hr
      · rw [← he]
        exact ok
      exact ih hr
    exact ih h

/-- A zero mask is returned for any invalid request. -/
def mask (g k s : ℕ) : ℕ :=
  let d := g*k
  let b := seed g k s k
  let z := b*(allBits/(2^d-1))
  if 0 < d ∧ d ∣ width ∧ z >>> d = z % 2^(width-d) ∧ z % 2^d = b then z else 0

theorem mask_sound {g k s a : ℕ} (h : Has (mask g k s) a) :
    0 < g ∧ g ∣ a+1+s ∧ Nat.Coprime ((a+1+s)/g) k := by
  unfold mask at h
  dsimp only at h
  split_ifs at h with valid
  swap
  · exact (has_no a h).elim
  obtain ⟨hd,hdiv,hper,hseed⟩ := valid
  have hg : 0 < g := Nat.pos_of_mul_pos_right hd
  unfold Has at h
  rw [bit_period hd hper _ (Nat.mod_lt a (show 0 < width by decide)),
    Nat.mod_mod_of_dvd a hdiv] at h
  have he : (seed g k s k).testBit (a%(g*k)) = true := by
    rw [← hseed,Nat.testBit_mod_two_pow,decide_eq_true (Nat.mod_lt a hd),Bool.true_and]
    exact h
  obtain ⟨hb,hc⟩ := seed_sound g k s _ _ he
  have hm := ((Nat.mod_modEq a (g*k)).add_right 1).add_right s
  have ha := (hm.dvd_iff (dvd_mul_right g k)).mp hb
  have hh : g * ((a%(g*k)+1+s)/g) ≡ g * ((a+1+s)/g) [MOD g*k] := by
    rw [Nat.mul_div_cancel' hb,Nat.mul_div_cancel' ha]
    exact hm
  refine ⟨hg,ha,Nat.coprime_iff_gcd_eq_one.mpr ?_⟩
  rw [← (Nat.ModEq.mul_left_cancel' hg.ne' hh).gcd_eq]
  exact hc

structure Box where
  x : ℕ
  y : ℕ
  z : ℕ
  deriving DecidableEq

def Box.hit (q : Box) (a b c : ℕ) : Prop :=
  Has q.x a ∧ Has q.y b ∧ Has q.z c

def noneBox : Box := ⟨0,0,0⟩
def fullBox : Box := ⟨allBits,allBits,allBits⟩

theorem empty_hit (a b c : ℕ) : ¬ noneBox.hit a b c := fun h => has_no a h.1

inductive Tree (α : Type) where
  | tip (row : α)
  | x (l r : Tree α)
  | y (l r : Tree α)
  | z (l r : Tree α)

def Tree.fold {α : Type} (f : α → Box) : Tree α → Box
  | .tip r => f r
  | .x l r =>
    let u := l.fold f
    let v := r.fold f
    ⟨u.x ||| v.x,u.y &&& v.y,u.z &&& v.z⟩
  | .y l r =>
    let u := l.fold f
    let v := r.fold f
    ⟨u.x &&& v.x,u.y ||| v.y,u.z &&& v.z⟩
  | .z l r =>
    let u := l.fold f
    let v := r.fold f
    ⟨u.x &&& v.x,u.y &&& v.y,u.z ||| v.z⟩

theorem Tree.pick {α : Type} {f : α → Box} {a b c : ℕ} (t : Tree α)
    (h : (t.fold f).hit a b c) : ∃ r, (f r).hit a b c := by
  induction t with
  | tip r => exact ⟨r,h⟩
  | x l r hl hr =>
    simp only [Tree.fold,Box.hit,Has,Nat.testBit_or,Nat.testBit_and,
      Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with ⟨h1|h1,⟨h2,h3⟩,h4,h5⟩
    · exact hl ⟨h1,h2,h4⟩
    · exact hr ⟨h1,h3,h5⟩
  | y l r hl hr =>
    simp only [Tree.fold,Box.hit,Has,Nat.testBit_or,Nat.testBit_and,
      Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with ⟨⟨h1,h2⟩,h3|h3,h4,h5⟩
    · exact hl ⟨h1,h3,h4⟩
    · exact hr ⟨h2,h3,h5⟩
  | z l r hl hr =>
    simp only [Tree.fold,Box.hit,Has,Nat.testBit_or,Nat.testBit_and,
      Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with ⟨⟨h1,h2⟩,⟨h3,h4⟩,h5|h5⟩
    · exact hl ⟨h1,h3,h5⟩
    · exact hr ⟨h2,h4,h5⟩

end A162657.SmoothProof

/-!
# Soundness of the three-prime certificate

For a row with lengths g, h, l, the initial sigma product includes the
auxiliary factor Z. The first prime's exponent is fixed before choosing
the row, so its longer geometric sum can contribute an arbitrary extra
valuation at one or both of the remaining primes.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
-/

namespace A162657.SmoothProof
open Finset ArithmeticFunction

def geom (p d : ℕ) : ℕ := (p^d-1)/(p-1)

theorem geom_sum {p : ℕ} (hp : p.Prime) (d : ℕ) :
    geom p d = ∑ i ∈ range d, p^i := (Nat.geomSum_eq hp.two_le d).symm

/-- Each entry specifies a base length, a coprimality modulus and a correction. -/
structure Leg where
  g : ℕ
  k : ℕ
  s : ℕ

def Leg.bits (l : Leg) : ℕ := mask l.g l.k l.s

def cycle (x r : ℕ) : ℕ :=
  if x%r = 1 then r else if r ∣ x+1 then 2 else 4

def NoExtra (p r g k : ℕ) : Prop :=
  let x := p^g
  let d := cycle x r
  0 < d ∧ r ∣ geom x d ∧ (∀ j : Fin d, j.val ≠ 0 → ¬ r ∣ geom x j.val) ∧
    1 < Nat.gcd d k

instance (p r g k : ℕ) : Decidable (NoExtra p r g k) := by
  unfold NoExtra
  infer_instance

theorem no_extra {p r g k t : ℕ} (hp : p.Prime) (hg : 0 < g) (ht : Nat.Coprime t k)
    (hc : NoExtra p r g k) : ¬ r ∣ ∑ i ∈ range t, (p^g)^i := by
  let x := p^g
  let d := cycle x r
  have hx : 2 ≤ x := hp.two_le.trans (Nat.le_self_pow (by omega) _)
  obtain ⟨hd,hp0,hrest,hn⟩ := hc
  intro hv
  have hdv : r ∣ ∑ i ∈ range d,x^i := by rw [Nat.geomSum_eq hx]; exact hp0
  have hw := hdv.trans (geom_multiple (dvd_mul_right d (t/d)))
  have he : d ∣ t := by
    apply Nat.dvd_of_mod_eq_zero
    by_contra h
    apply hrest ⟨t%d,Nat.mod_lt _ hd⟩ h
    change r ∣ (x^(t%d)-1)/(x-1)
    rw [← Nat.geomSum_eq hx]
    have hs : r ∣ ∑ i ∈ range (t%d+d*(t/d)),x^i := by rw [Nat.mod_add_div]; exact hv
    rw [geom_block] at hs
    exact (Nat.dvd_add_left (hw.mul_left _)).mp hs
  exact hn.ne (Nat.coprime_iff_gcd_eq_one.mp (ht.of_dvd_left he)).symm

theorem own_unit {p g t : ℕ} (hp : p.Prime) (hg : 0 < g) (ht : 0 < t) :
    ¬ p ∣ ∑ i ∈ range t, (p^g)^i := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [sum_split]
  intro dv
  have hd := (dvd_pow_self p hg.ne').mul_right (∑ i ∈ range u, (p^g)^i)
  exact hp.not_dvd_one ((Nat.dvd_add_left hd).mp dv)

theorem leg_factor {p a : ℕ} (hp : p.Prime) (l : Leg) (h : Has l.bits a) :
    ∃ t : ℕ, 0 < l.g ∧ 0 < t ∧ Nat.Coprime t l.k ∧
      sigma 1 (p^(a+l.s)) = geom p l.g * ∑ j ∈ range t, (p^l.g)^j := by
  obtain ⟨hg,hd,hc⟩ := mask_sound h
  let t := (a+1+l.s)/l.g
  have he : a+l.s+1 = l.g*t := by unfold t; rw [Nat.mul_div_cancel' hd]; omega
  refine ⟨t,hg,Nat.pos_of_ne_zero (fun h0 => by rw [h0,mul_zero] at he; omega),hc,?_⟩
  rw [sigma_one_apply_prime_pow hp,he,geom_sum hp,geom_product,mul_comm]

theorem fixed_leg {p q r a : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (l : Leg) (cq : NoExtra p q l.g l.k) (cr : NoExtra p r l.g l.k)
    (h : Has l.bits a) :
    ∃ V, sigma 1 (p^(a+l.s)) = geom p l.g * V ∧ Nat.Coprime (p*q*r) V := by
  obtain ⟨t,hg,ht,hc,he⟩ := leg_factor hp l h
  exact ⟨_,he,((hp.coprime_iff_not_dvd.mpr (own_unit hp hg ht)).mul_left
    (hq.coprime_iff_not_dvd.mpr (no_extra hp hg hc cq))).mul_left
    (hr.coprime_iff_not_dvd.mpr (no_extra hp hg hc cr))⟩

theorem free_leg {p q r a : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (l : Leg) (h : Has l.bits a) :
    ∃ i j V : ℕ, sigma 1 (p^(a+l.s)) = geom p l.g * (q^i*r^j*V) ∧
      Nat.Coprime (p*q*r) V ∧ (NoExtra p q l.g l.k → i = 0) ∧
      (NoExtra p r l.g l.k → j = 0) := by
  obtain ⟨t,hg,ht,hc,he⟩ := leg_factor hp l h
  obtain ⟨i,j,V,hw,cv⟩ := split_pair hq hr hp (own_unit hp hg ht)
  refine ⟨i,j,V,he.trans (congrArg _ hw),by rwa [show p*q*r=q*r*p by ring],?_,?_⟩
  · intro cq
    by_contra hi
    apply no_extra hp hg hc cq
    rw [hw]
    exact ((dvd_pow_self q hi).mul_right _).mul_right _
  · intro cr
    by_contra hj
    apply no_extra hp hg hc cr
    rw [hw]
    exact ((dvd_pow_self r hj).mul_left _).mul_right _

theorem balanced {p q r a b c i j k Z V : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hne : p ≠ q) (hcr : Nat.Coprime (p*q) r)
    (hz : 0 < Z) (cz : Nat.Coprime (p*q*r) Z) (cv : Nat.Coprime (p*q*r) V)
    (he : sigma 1 (p^(a+i))*sigma 1 (q^(b+j))*sigma 1 (r^(c+k))*sigma 1 Z =
      p^i*q^j*r^k*(Z*V)) : Realized (p^a*q^b*r^c) := by
  let m := p^(a+i)*q^(b+j)*r^(c+k)*Z
  obtain ⟨hzpq,hzr⟩ := Nat.coprime_mul_iff_left.mp cz
  obtain ⟨hzp,hzq⟩ := Nat.coprime_mul_iff_left.mp hzpq
  obtain ⟨hpr,hqr⟩ := Nat.coprime_mul_iff_left.mp hcr
  obtain ⟨hvpq,hvr⟩ := Nat.coprime_mul_iff_left.mp cv
  obtain ⟨hvp,hvq⟩ := Nat.coprime_mul_iff_left.mp hvpq
  have cp := Nat.coprime_pow_primes (a+i) (b+j) hp hq hne
  have cq := ((hpr.pow_left (a+i)).mul_left (hqr.pow_left (b+j))).pow_right (c+k)
  have cw := ((hzp.pow_left (a+i)).mul_left (hzq.pow_left (b+j))).mul_left (hzr.pow_left (c+k))
  have pos (x y z : ℕ) := mul_pos (mul_pos (pow_pos hp.pos x) (pow_pos hq.pos y)) (pow_pos hr.pos z)
  have hm : 0 < m := mul_pos (pos (a+i) (b+j) (c+k)) hz
  refine ⟨m,hm,den_of m _ V hm (pos a b c) ?_
    (((hvp.pow_left a).mul_left (hvq.pow_left b)).mul_left (hvr.pow_left c)).symm⟩
  unfold m
  rw [← sigma_one_apply,isMultiplicative_sigma.map_mul_of_coprime cw,
    isMultiplicative_sigma.map_mul_of_coprime cq,isMultiplicative_sigma.map_mul_of_coprime cp,he]
  simp only [pow_add]
  ring

def allowed : List ℕ :=
  [7,11,13,17,19,29,31,37,41,43,47,61,71,73,79,83,89,97,109,127,151,157,181,193,241,
   257,271,293,313,331,383,463,509,521,601,631,661,673,769,829,1171,1321,1741,4561,5167,
   6481,9161,11489,23311,63901]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem allowed_prime : ∀ p ∈ allowed, Nat.Prime p := by
  simp only [allowed,List.forall_mem_cons]
  norm_num

structure Row where
  v : Leg
  w : Leg
  terms : List (ℕ × ℕ)

def Row.z (t : Row) : ℕ := (t.terms.map (fun u => u.1^u.2)).prod
def Row.weight (t : Row) : ℕ := (t.terms.map (fun u => geom u.1 (u.2+1))).prod

def Row.total (p q r : ℕ) (u : Leg) (t : Row) :=
  geom p u.g * geom q t.v.g * geom r t.w.g * t.weight

def Row.cost (p q r : ℕ) (u : Leg) (t : Row) :=
  p^u.s * q^t.v.s * r^t.w.s * t.z

def Row.Valid (p q r : ℕ) (u : Leg) (t : Row) : Prop :=
  NoExtra q p t.v.g t.v.k ∧ NoExtra q r t.v.g t.v.k ∧
  NoExtra r p t.w.g t.w.k ∧ NoExtra r q t.w.g t.w.k ∧
  (∀ x ∈ t.terms, x.1 ∈ allowed) ∧
  (t.terms.map (fun x => x.1^x.2)).Pairwise Nat.Coprime ∧
  0 < t.z ∧ Nat.Coprime (p*q*r) t.z ∧ t.cost p q r u ∣ t.total p q r u ∧
  Nat.Coprime (p*q*r) (t.total p q r u / t.cost p q r u)

instance (p q r : ℕ) (u : Leg) (t : Row) : Decidable (t.Valid p q r u) := by
  unfold Row.Valid
  infer_instance

def rowBox (p q r : ℕ) (u : Leg) (t : Row) : Box :=
  if t.Valid p q r u then ⟨allBits,t.v.bits,t.w.bits⟩ else noneBox

set_option maxHeartbeats 1300000 in
theorem realize_row {p q r a b c i j V : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hne : p ≠ q) (hcr : Nat.Coprime (p*q) r)
    (u : Leg) (he : sigma 1 (p^(a+u.s)) = geom p u.g * (q^i*r^j*V))
    (cv : Nat.Coprime (p*q*r) V)
    (t : Row) (hit : (rowBox p q r u t).hit a (b+i) (c+j)) :
    Realized (p^a*q^b*r^c) := by
  unfold rowBox at hit
  split_ifs at hit with hok
  swap
  · exact (empty_hit _ _ _ hit).elim
  obtain ⟨hqp,hqr,hrp,hrq,pr,sep,hz,cz,hpay,cd⟩ := hok
  obtain ⟨L,hl,cl⟩ := fixed_leg hq hp hr t.v hqp hqr hit.2.1
  obtain ⟨R,hR,cR⟩ := fixed_leg hr hp hq t.w hrp hrq hit.2.2
  rw [show q*p*r=p*q*r by ring] at cl
  rw [show r*p*q=p*q*r by ring] at cR
  have wt : sigma 1 t.z = t.weight :=
    factor_weight t.terms (fun x hx => allowed_prime _ (pr x hx)) sep
  let D := t.total p q r u / t.cost p q r u
  change Nat.Coprime (p*q*r) D at cd
  have hD : t.total p q r u = t.cost p q r u * D := (Nat.mul_div_cancel' hpay).symm
  apply balanced (i:=u.s) (j:=i+t.v.s) (k:=j+t.w.s) hp hq hr hne hcr hz cz
    (((cv.mul_right cl).mul_right cR).mul_right cd)
  rw [he,← add_assoc b,← add_assoc c,hl,hR,wt]
  calc
    _ = t.total p q r u * (q^i*r^j*V*L*R) := by unfold Row.total; ac_rfl
    _ = _ := by rw [hD,Row.cost,pow_add,pow_add]; ac_rfl

structure Group where
  u : Leg
  rows : Tree Row

def groupBox (p q r : ℕ) (f : Group) : Box :=
  let b := f.rows.fold (rowBox p q r f.u)
  if (b.y = allBits ∨ NoExtra p q f.u.g f.u.k) ∧
     (b.z = allBits ∨ NoExtra p r f.u.g f.u.k)
  then ⟨f.u.bits &&& b.x,b.y,b.z⟩ else noneBox

theorem group_sound {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hne : p ≠ q) (hcr : Nat.Coprime (p*q) r)
    (f : Group) (h : (groupBox p q r f).hit a b c) :
    Realized (p^a*q^b*r^c) := by
  let d := f.rows.fold (rowBox p q r f.u)
  unfold groupBox at h
  dsimp only at h
  split_ifs at h with ht
  swap
  · exact (empty_hit _ _ _ h).elim
  change Has (f.u.bits &&& d.x) a ∧ Has d.y b ∧ Has d.z c at h
  have h1 := h.1
  unfold Has at h1
  rw [Nat.testBit_and,Bool.and_eq_true] at h1
  obtain ⟨i,j,V,he,cv,hi,hj⟩ := free_leg hp hq hr f.u h1.1
  have hy : Has d.y (b+i) := by
    rcases ht.1 with hf|hn
    · change d.y = allBits at hf
      rw [hf]
      exact has_all _
    rw [hi hn,add_zero]
    exact h.2.1
  have hz : Has d.z (c+j) := by
    rcases ht.2 with hf|hn
    · change d.z = allBits at hf
      rw [hf]
      exact has_all _
    rw [hj hn,add_zero]
    exact h.2.2
  have hh : d.hit a (b+i) (c+j) := ⟨h1.2,hy,hz⟩
  obtain ⟨t,hit⟩ := f.rows.pick hh
  exact realize_row hp hq hr hne hcr f.u he cv t hit

/-- The first coordinate of a group can be any one of the three primes. -/
inductive Ticket where
  | two (f : Group)
  | three (f : Group)
  | five (f : Group)

def place : Ticket → Box
  | .two f => groupBox 2 3 5 f
  | .three f =>
    let b := groupBox 3 2 5 f
    ⟨b.y,b.x,b.z⟩
  | .five f =>
    let b := groupBox 5 2 3 f
    ⟨b.y,b.z,b.x⟩

theorem place_sound {a b c : ℕ} (t : Ticket) (h : (place t).hit a b c) :
    Realized (2^a*3^b*5^c) := by
  cases t with
  | two f =>
    exact group_sound (p:=2) (q:=3) (r:=5) (by decide) (by decide) (by decide)
      (by decide) (by decide) f h
  | three f =>
    rw [mul_comm (2^a) (3^b)]
    exact group_sound (p:=3) (q:=2) (r:=5) (by decide) (by decide) (by decide)
      (by decide) (by decide) f ⟨h.2.1,h.1,h.2.2⟩
  | five f =>
    rw [show 2^a*3^b*5^c = (5:ℕ)^c*2^a*3^b by ring]
    exact group_sound (p:=5) (q:=2) (r:=3) (by decide) (by decide) (by decide)
      (by decide) (by decide) f ⟨h.2.2,h.1,h.2.1⟩

theorem finish (tree : Tree Ticket) (ok : tree.fold place = fullBox) (a b c : ℕ) :
    Realized (2^a*3^b*5^c) := by
  have h : (tree.fold place).hit a b c := by
    rw [ok]
    exact ⟨has_all a,has_all b,has_all c⟩
  obtain ⟨t,ht⟩ := tree.pick h
  exact place_sound t ht

end A162657.SmoothProof

/-!
# Every 5-smooth positive integer occurs as an abundancy denominator

The certificate is a finite cover. All prime powers, geometric sums, coprimality
tests, corrections, residue masks and merges are checked by the Lean kernel.
The blocks are indexed from 0 to 269.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
-/

namespace A162657.SmoothProof

private def block000 : Ticket := .two ⟨⟨12,15,4⟩,
  (.tip ⟨⟨1,2,4⟩, ⟨6,6,1⟩, [(7,1)]⟩)⟩

private def block001 : Ticket := .two ⟨⟨9,2,7⟩,
  (.tip ⟨⟨1,2,2⟩, ⟨4,6,1⟩, [(7,2), (13,1), (19,1), (37,1), (73,1)]⟩)⟩

private def block002 : Ticket := .two ⟨⟨12,15,4⟩,
  (.tip ⟨⟨2,2,3⟩, ⟨2,6,1⟩, [(13,1)]⟩)⟩

private def block003 : Ticket := .two ⟨⟨2,6,2⟩,
  (.tip ⟨⟨2,2,1⟩, ⟨1,2,0⟩, []⟩)⟩

private def block004 : Ticket := .two ⟨⟨12,5,2⟩,
  (.y (.tip ⟨⟨1,2,5⟩, ⟨6,6,1⟩, [(7,2), (13,1)]⟩) (.tip ⟨⟨1,2,4⟩, ⟨6,6,1⟩, [(13,1)]⟩))⟩

private def block005 : Ticket := .two ⟨⟨3,2,5⟩,
  (.tip ⟨⟨1,2,2⟩, ⟨4,6,1⟩, [(7,2), (13,1), (19,1)]⟩)⟩

private def block006 : Ticket := .two ⟨⟨12,15,2⟩,
  (.tip ⟨⟨1,2,4⟩, ⟨2,6,1⟩, [(7,2), (13,1)]⟩)⟩

private def block007 : Ticket := .two ⟨⟨9,2,13⟩,
  (.tip ⟨⟨1,2,2⟩, ⟨6,6,1⟩, [(7,1), (19,1), (31,1), (37,1), (73,1)]⟩)⟩

private def block008 : Ticket := .two ⟨⟨4,15,2⟩,
  (.tip ⟨⟨1,2,2⟩, ⟨4,6,1⟩, []⟩)⟩

private def block009 : Ticket := .two ⟨⟨4,15,2⟩,
  (.tip ⟨⟨3,2,2⟩, ⟨2,6,1⟩, [(13,1)]⟩)⟩

private def block010 : Ticket := .two ⟨⟨300,3,2⟩,
  (.z (.tip ⟨⟨1,2,4⟩, ⟨1,2,4⟩, [(89,1), (63901,1)]⟩) (.tip ⟨⟨1,2,2⟩, ⟨1,2,3⟩, [(331,1)]⟩))⟩

private def block011 : Ticket := .two ⟨⟨30,6,14⟩,
  (.tip ⟨⟨1,2,4⟩, ⟨1,2,0⟩, [(7,1), (11,1), (31,1), (83,1), (331,1)]⟩)⟩

private def block012 : Ticket := .two ⟨⟨60,15,2⟩,
  (.tip ⟨⟨1,2,2⟩, ⟨1,2,2⟩, [(331,1)]⟩)⟩

private def block013 : Ticket := .two ⟨⟨9,2,1⟩,
  (.tip ⟨⟨1,2,0⟩, ⟨1,2,0⟩, [(73,1)]⟩)⟩

private def block014 : Ticket := .two ⟨⟨30,6,2⟩,
  (.tip ⟨⟨1,2,2⟩, ⟨1,2,0⟩, [(331,1)]⟩)⟩

private def block015 : Ticket := .two ⟨⟨15,2,11⟩,
  (.tip ⟨⟨1,2,0⟩, ⟨1,2,0⟩, [(7,1), (31,1), (151,1)]⟩)⟩

private def block016 : Ticket := .two ⟨⟨6,6,4⟩,
  (.tip ⟨⟨3,2,2⟩, ⟨1,2,0⟩, [(7,1), (13,1)]⟩)⟩

private def block017 : Ticket := .two ⟨⟨6,6,2⟩,
  (.tip ⟨⟨2,2,2⟩, ⟨1,2,0⟩, []⟩)⟩

private def block018 : Ticket := .two ⟨⟨3,2,5⟩,
  (.tip ⟨⟨2,2,0⟩, ⟨1,2,0⟩, [(7,1)]⟩)⟩

private def block019 : Ticket := .two ⟨⟨3,2,1⟩,
  (.tip ⟨⟨3,2,1⟩, ⟨1,2,0⟩, [(7,2), (13,1)]⟩)⟩

private def block020 : Ticket := .two ⟨⟨2,6,0⟩,
  (.tip ⟨⟨1,2,1⟩, ⟨1,2,0⟩, []⟩)⟩

private def block021 : Ticket := .two ⟨⟨15,2,15⟩,
  (.tip ⟨⟨1,2,1⟩, ⟨4,6,1⟩, [(7,1), (19,1), (31,1), (151,1)]⟩)⟩

private def block022 : Ticket := .two ⟨⟨30,6,18⟩,
  (.tip ⟨⟨1,2,3⟩, ⟨4,6,1⟩, [(7,1), (13,1), (19,1), (31,1), (151,1), (331,1)]⟩)⟩

private def block023 : Ticket := .two ⟨⟨30,6,18⟩,
  (.tip ⟨⟨12,10,4⟩, ⟨1,2,2⟩, [(7,2), (11,1), (13,1), (19,1), (31,1), (151,1), (331,1)]⟩)⟩

private def block024 : Ticket := .two ⟨⟨45,2,15⟩,
  (.tip ⟨⟨1,2,1⟩, ⟨2,6,1⟩, [(7,1), (19,1), (31,1), (73,1), (151,1)]⟩)⟩

private def block025 : Ticket := .two ⟨⟨12,15,12⟩,
  (.tip ⟨⟨6,2,4⟩, ⟨2,6,1⟩, [(7,1), (13,2), (31,1), (61,1)]⟩)⟩

private def block026 : Ticket := .two ⟨⟨30,3,12⟩,
  (.z
    (.tip ⟨⟨4,10,4⟩, ⟨1,2,1⟩, [(7,1), (11,1), (83,1), (331,1)]⟩)
    (.tip ⟨⟨2,2,2⟩, ⟨1,2,0⟩, [(7,1), (31,1), (331,1)]⟩))⟩

private def block027 : Ticket := .two ⟨⟨5,2,7⟩,
  (.tip ⟨⟨2,2,0⟩, ⟨1,2,0⟩, [(31,1)]⟩)⟩

private def block028 : Ticket := .two ⟨⟨4,15,8⟩,
  (.tip ⟨⟨2,2,2⟩, ⟨4,6,1⟩, [(7,1), (13,1)]⟩)⟩

private def block029 : Ticket := .two ⟨⟨45,2,9⟩,
  (.tip ⟨⟨2,2,0⟩, ⟨1,2,0⟩, [(7,1), (73,1), (151,1)]⟩)⟩

private def block030 : Ticket := .two ⟨⟨9,2,9⟩,
  (.tip ⟨⟨3,2,1⟩, ⟨2,6,1⟩, [(7,1), (13,1), (19,1), (37,1), (73,1)]⟩)⟩

private def block031 : Ticket := .two ⟨⟨3,2,3⟩,
  (.tip ⟨⟨1,2,3⟩, ⟨6,6,1⟩, [(7,2), (19,1)]⟩)⟩

private def block032 : Ticket := .two ⟨⟨30,6,6⟩,
  (.tip ⟨⟨1,2,5⟩, ⟨1,2,0⟩, [(7,2), (11,1), (83,1), (331,1)]⟩)⟩

private def block033 : Ticket := .two ⟨⟨2,6,4⟩,
  (.tip ⟨⟨3,2,1⟩, ⟨1,2,0⟩, [(7,1), (13,1)]⟩)⟩

private def block034 : Ticket := .two ⟨⟨9,2,3⟩,
  (.tip ⟨⟨3,2,1⟩, ⟨1,2,0⟩, [(7,2), (13,1), (37,1), (73,1)]⟩)⟩

private def block035 : Ticket := .two ⟨⟨3,2,3⟩,
  (.tip ⟨⟨1,2,0⟩, ⟨1,2,0⟩, [(7,1)]⟩)⟩

private def block036 : Ticket := .two ⟨⟨15,2,13⟩,
  (.tip ⟨⟨1,2,0⟩, ⟨1,2,1⟩, [(7,1), (19,1), (31,1), (151,1)]⟩)⟩

private def block037 : Ticket := .two ⟨⟨45,2,17⟩,
  (.tip ⟨⟨1,2,0⟩, ⟨1,2,1⟩, [(7,1), (19,1), (31,1), (73,1), (151,1), (631,1)]⟩)⟩

private def block038 : Ticket := .two ⟨⟨45,2,21⟩,
  (.tip ⟨⟨1,2,0⟩, ⟨1,2,1⟩, [(7,1), (19,1), (31,1), (73,1), (151,1), (631,1), (23311,1)]⟩)⟩

private def block039 : Ticket := .two ⟨⟨45,2,19⟩,
  (.tip ⟨⟨1,2,0⟩, ⟨1,2,1⟩, [(7,1), (31,1), (73,1), (79,1), (151,1), (631,1)]⟩)⟩

private def block040 : Ticket := .two ⟨⟨9,2,9⟩,
  (.tip ⟨⟨1,2,0⟩, ⟨3,2,1⟩, [(19,1), (31,1), (37,1), (73,1)]⟩)⟩

private def block041 : Ticket := .two ⟨⟨12,15,8⟩,
  (.tip ⟨⟨1,2,2⟩, ⟨3,2,1⟩, [(7,1), (31,1)]⟩)⟩

private def block042 : Ticket := .two ⟨⟨30,6,16⟩,
  (.tip ⟨⟨1,2,4⟩, ⟨2,6,0⟩, [(7,1), (11,1), (31,1), (151,1), (331,1)]⟩)⟩

private def block043 : Ticket := .two ⟨⟨30,6,14⟩,
  (.tip ⟨⟨1,2,4⟩, ⟨2,6,0⟩, [(7,1), (11,1), (31,1), (151,1)]⟩)⟩

private def block044 : Ticket := .two ⟨⟨15,2,7⟩,
  (.tip ⟨⟨3,2,2⟩, ⟨2,6,0⟩, [(7,2), (13,1), (31,1)]⟩)⟩

private def block045 : Ticket := .two ⟨⟨10,6,6⟩,
  (.tip ⟨⟨1,2,2⟩, ⟨2,6,0⟩, [(31,1)]⟩)⟩

private def block046 : Ticket := .two ⟨⟨36,5,14⟩,
  (.y
    (.z
      (.y
        (.tip ⟨⟨1,2,5⟩, ⟨6,6,4⟩, [(7,3), (13,1), (19,1), (31,1), (37,1)]⟩)
        (.tip ⟨⟨1,2,8⟩, ⟨30,6,4⟩, [(7,3), (11,1), (13,1), (19,1), (37,1), (71,1)]⟩))
      (.y
        (.tip ⟨⟨2,2,6⟩, ⟨5,2,3⟩, [(7,1), (11,1), (13,1), (19,1), (71,1), (109,1)]⟩)
        (.tip ⟨⟨1,2,6⟩, ⟨5,2,3⟩, [(7,1), (11,1), (13,1), (19,1), (37,1), (71,1), (73,1), (109,1)]⟩)))
    (.tip ⟨⟨2,2,4⟩, ⟨1,2,1⟩, [(7,1), (13,1), (19,2), (37,1), (127,1)]⟩))⟩

private def block047 : Ticket := .two ⟨⟨18,2,4⟩,
  (.y (.tip ⟨⟨1,2,3⟩, ⟨1,2,1⟩, [(19,1), (37,1), (73,1)]⟩) (.tip ⟨⟨1,2,4⟩, ⟨2,6,0⟩, [(7,1)]⟩))⟩

private def block048 : Ticket := .two ⟨⟨18,2,8⟩,
  (.y
    (.y
      (.tip ⟨⟨2,2,5⟩, ⟨2,6,0⟩, [(7,1), (19,2), (37,1), (73,1)]⟩)
      (.tip ⟨⟨2,2,3⟩, ⟨1,2,1⟩, [(7,1), (19,1), (73,1)]⟩))
    (.tip ⟨⟨1,2,3⟩, ⟨3,2,1⟩, [(19,1), (31,1), (73,1)]⟩))⟩

private def block049 : Ticket := .two ⟨⟨12,15,6⟩,
  (.tip ⟨⟨1,2,2⟩, ⟨3,2,1⟩, [(13,1), (31,1)]⟩)⟩

private def block050 : Ticket := .two ⟨⟨9,2,7⟩,
  (.tip ⟨⟨1,2,0⟩, ⟨1,2,1⟩, [(7,1), (19,1), (37,1), (73,1)]⟩)⟩

private def block051 : Ticket := .two ⟨⟨2,6,2⟩,
  (.tip ⟨⟨3,2,2⟩, ⟨2,6,0⟩, [(13,1)]⟩)⟩

private def block052 : Ticket := .two ⟨⟨1,2,1⟩,
  (.tip ⟨⟨1,2,1⟩, ⟨2,6,0⟩, []⟩)⟩

private def block053 : Ticket := .two ⟨⟨1,2,9⟩,
  (.tip ⟨⟨24,10,4⟩, ⟨2,6,1⟩, [(7,2), (13,1), (19,2), (37,1), (41,1), (73,1)]⟩)⟩

private def block054 : Ticket := .two ⟨⟨6,6,12⟩,
  (.tip ⟨⟨6,2,2⟩, ⟨3,2,2⟩, [(7,3), (13,1), (31,1)]⟩)⟩

private def block055 : Ticket := .two ⟨⟨2,6,8⟩,
  (.tip ⟨⟨6,2,2⟩, ⟨3,2,0⟩, [(7,2), (13,1), (31,1)]⟩)⟩

private def block056 : Ticket := .two ⟨⟨15,2,7⟩,
  (.tip ⟨⟨1,2,5⟩, ⟨6,6,1⟩, [(7,2), (19,1), (31,2), (83,1), (331,1)]⟩)⟩

private def block057 : Ticket := .two ⟨⟨12,15,4⟩,
  (.tip ⟨⟨1,2,3⟩, ⟨2,6,1⟩, [(7,1)]⟩)⟩

private def block058 : Ticket := .two ⟨⟨15,2,9⟩,
  (.tip ⟨⟨1,2,1⟩, ⟨2,6,1⟩, [(7,1), (19,1), (151,1)]⟩)⟩

private def block059 : Ticket := .two ⟨⟨4,15,4⟩,
  (.tip ⟨⟨6,2,2⟩, ⟨2,6,1⟩, [(13,1)]⟩)⟩

private def block060 : Ticket := .two ⟨⟨45,2,21⟩,
  (.tip ⟨⟨1,2,1⟩, ⟨1,2,0⟩, [(7,1), (31,1), (37,1), (47,1), (73,1), (151,1), (23311,1)]⟩)⟩

private def block061 : Ticket := .two ⟨⟨30,6,10⟩,
  (.tip ⟨⟨1,2,3⟩, ⟨1,2,0⟩, [(7,1), (11,1), (31,1)]⟩)⟩

private def block062 : Ticket := .two ⟨⟨15,2,13⟩,
  (.tip ⟨⟨6,2,2⟩, ⟨1,2,0⟩, [(7,2), (13,1), (19,2), (127,1), (151,1)]⟩)⟩

private def block063 : Ticket := .two ⟨⟨1,2,7⟩,
  (.tip ⟨⟨6,2,2⟩, ⟨4,6,1⟩, [(7,2), (13,1), (19,1)]⟩)⟩

private def block064 : Ticket := .two ⟨⟨2,6,6⟩,
  (.tip ⟨⟨12,10,2⟩, ⟨1,2,2⟩, [(7,2), (13,1), (19,1)]⟩)⟩

private def block065 : Ticket := .two ⟨⟨1,2,5⟩,
  (.tip ⟨⟨12,10,2⟩, ⟨4,6,1⟩, [(13,2)]⟩)⟩

private def block066 : Ticket := .two ⟨⟨1,2,5⟩,
  (.tip ⟨⟨12,10,2⟩, ⟨2,6,1⟩, [(7,2), (13,1)]⟩)⟩

private def block067 : Ticket := .two ⟨⟨5,2,3⟩,
  (.tip ⟨⟨1,2,3⟩, ⟨6,6,0⟩, [(31,2), (331,1)]⟩)⟩

private def block068 : Ticket := .two ⟨⟨4,15,8⟩,
  (.tip ⟨⟨12,10,2⟩, ⟨1,2,3⟩, [(7,2), (13,1), (19,1), (37,1), (73,1)]⟩)⟩

private def block069 : Ticket := .two ⟨⟨3,2,3⟩,
  (.tip ⟨⟨3,2,1⟩, ⟨1,2,1⟩, [(7,2), (13,1), (19,1)]⟩)⟩

private def block070 : Ticket := .two ⟨⟨4,15,0⟩,
  (.tip ⟨⟨1,2,1⟩, ⟨1,2,1⟩, []⟩)⟩

private def block071 : Ticket := .two ⟨⟨2,6,4⟩,
  (.tip ⟨⟨1,2,3⟩, ⟨6,6,0⟩, [(7,1)]⟩)⟩

private def block072 : Ticket := .two ⟨⟨3,2,1⟩,
  (.tip ⟨⟨1,2,3⟩, ⟨6,6,0⟩, [(7,2)]⟩)⟩

private def block073 : Ticket := .two ⟨⟨1,2,3⟩,
  (.tip ⟨⟨2,2,2⟩, ⟨6,6,0⟩, []⟩)⟩

private def block074 : Ticket := .two ⟨⟨1,2,1⟩,
  (.tip ⟨⟨1,2,2⟩, ⟨6,6,0⟩, []⟩)⟩

private def block075 : Ticket := .two ⟨⟨45,2,15⟩,
  (.tip ⟨⟨1,2,0⟩, ⟨1,2,1⟩, [(7,1), (19,1), (31,1), (37,1), (73,1), (151,1)]⟩)⟩

private def block076 : Ticket := .two ⟨⟨12,15,0⟩,
  (.tip ⟨⟨1,2,2⟩, ⟨1,2,1⟩, []⟩)⟩

private def block077 : Ticket := .two ⟨⟨2,6,4⟩,
  (.tip ⟨⟨1,2,2⟩, ⟨8,6,0⟩, [(13,1)]⟩)⟩

private def block078 : Ticket := .two ⟨⟨6,6,6⟩,
  (.tip ⟨⟨1,2,4⟩, ⟨8,6,0⟩, [(7,2), (13,1), (157,1), (313,1)]⟩)⟩

private def block079 : Ticket := .two ⟨⟨2,6,6⟩,
  (.tip ⟨⟨1,2,2⟩, ⟨8,6,0⟩, [(13,1), (157,1), (313,1)]⟩)⟩

private def block080 : Ticket := .two ⟨⟨2,6,8⟩,
  (.tip ⟨⟨1,2,2⟩, ⟨8,6,0⟩, [(7,1), (13,1), (313,1)]⟩)⟩

private def block081 : Ticket := .two ⟨⟨1,2,3⟩,
  (.tip ⟨⟨1,2,1⟩, ⟨8,6,0⟩, []⟩)⟩

private def block082 : Ticket := .two ⟨⟨4,15,6⟩,
  (.tip ⟨⟨1,2,2⟩, ⟨8,6,1⟩, [(13,1), (157,1), (313,1)]⟩)⟩

private def block083 : Ticket := .two ⟨⟨3,2,7⟩,
  (.tip ⟨⟨1,2,2⟩, ⟨8,6,1⟩, [(7,2), (13,1), (19,1), (313,1)]⟩)⟩

private def block084 : Ticket := .two ⟨⟨1,2,13⟩,
  (.tip ⟨⟨1,2,1⟩, ⟨8,6,1⟩, [(7,1), (13,1), (79,1), (157,1), (313,1)]⟩)⟩

private def block085 : Ticket := .two ⟨⟨1,2,3⟩,
  (.tip ⟨⟨3,2,2⟩, ⟨4,6,0⟩, [(13,2), (61,1)]⟩)⟩

private def block086 : Ticket := .two ⟨⟨1,2,3⟩,
  (.tip ⟨⟨1,2,1⟩, ⟨4,6,0⟩, [(13,1)]⟩)⟩

private def block087 : Ticket := .two ⟨⟨1,2,3⟩,
  (.tip ⟨⟨2,2,1⟩, ⟨2,6,0⟩, []⟩)⟩

private def block088 : Ticket := .two ⟨⟨1,2,5⟩,
  (.tip ⟨⟨2,2,1⟩, ⟨8,6,0⟩, []⟩)⟩

private def block089 : Ticket := .two ⟨⟨1,2,5⟩,
  (.tip ⟨⟨2,2,1⟩, ⟨4,6,0⟩, [(13,1)]⟩)⟩

private def block090 : Ticket := .two ⟨⟨1,2,3⟩,
  (.tip ⟨⟨6,2,1⟩, ⟨1,2,0⟩, [(7,2), (13,1)]⟩)⟩

private def block091 : Ticket := .two ⟨⟨1,2,7⟩,
  (.tip ⟨⟨3,2,3⟩, ⟨6,6,0⟩, [(7,2), (13,1), (31,1)]⟩)⟩

private def block092 : Ticket := .two ⟨⟨1,2,5⟩,
  (.tip ⟨⟨6,2,0⟩, ⟨1,2,0⟩, [(7,1)]⟩)⟩

private def block093 : Ticket := .two ⟨⟨2,6,6⟩,
  (.tip ⟨⟨1,2,2⟩, ⟨4,6,0⟩, [(7,1), (13,1)]⟩)⟩

private def block094 : Ticket := .two ⟨⟨2,6,8⟩,
  (.tip ⟨⟨6,2,3⟩, ⟨4,6,0⟩, [(7,1), (13,2), (61,1)]⟩)⟩

private def block095 : Ticket := .two ⟨⟨2,6,4⟩,
  (.tip ⟨⟨6,2,3⟩, ⟨4,6,0⟩, [(13,2)]⟩)⟩

private def block096 : Ticket := .two ⟨⟨6,6,4⟩,
  (.tip ⟨⟨6,2,3⟩, ⟨1,2,1⟩, [(7,2), (19,1)]⟩)⟩

private def block097 : Ticket := .two ⟨⟨8,15,8⟩,
  (.tip ⟨⟨2,2,3⟩, ⟨3,2,1⟩, [(17,1), (31,1)]⟩)⟩

private def block098 : Ticket := .two ⟨⟨8,15,4⟩,
  (.tip ⟨⟨6,2,3⟩, ⟨1,2,1⟩, [(13,1), (17,1)]⟩)⟩

private def block099 : Ticket := .two ⟨⟨3,2,3⟩,
  (.tip ⟨⟨1,2,2⟩, ⟨4,6,0⟩, [(7,2), (13,1)]⟩)⟩

private def block100 : Ticket := .two ⟨⟨12,15,4⟩,
  (.tip ⟨⟨1,2,2⟩, ⟨1,2,1⟩, [(7,1), (13,1)]⟩)⟩

private def block101 : Ticket := .two ⟨⟨1,2,1⟩,
  (.tip ⟨⟨3,2,0⟩, ⟨1,2,0⟩, [(13,1)]⟩)⟩

private def block102 : Ticket := .two ⟨⟨2,6,7⟩,
  (.tip ⟨⟨24,10,4⟩, ⟨2,6,1⟩, [(7,2), (13,1), (41,1)]⟩)⟩

private def block103 : Ticket := .two ⟨⟨2,6,7⟩,
  (.tip ⟨⟨12,10,4⟩, ⟨2,6,1⟩, [(7,2), (13,1), (19,2), (37,1), (73,1)]⟩)⟩

private def block104 : Ticket := .two ⟨⟨4,15,1⟩,
  (.tip ⟨⟨1,2,3⟩, ⟨6,6,1⟩, []⟩)⟩

private def block105 : Ticket := .two ⟨⟨4,15,9⟩,
  (.tip ⟨⟨1,2,3⟩, ⟨6,6,1⟩, [(7,1), (31,1)]⟩)⟩

private def block106 : Ticket := .two ⟨⟨45,2,10⟩,
  (.tip ⟨⟨1,2,1⟩, ⟨2,6,1⟩, [(7,1), (19,1), (73,1), (151,1)]⟩)⟩

private def block107 : Ticket := .two ⟨⟨9,2,10⟩,
  (.tip ⟨⟨1,2,3⟩, ⟨6,6,1⟩, [(7,2), (19,1), (31,1), (37,1), (73,1)]⟩)⟩

private def block108 : Ticket := .two ⟨⟨4,15,3⟩,
  (.tip ⟨⟨2,2,2⟩, ⟨2,6,1⟩, []⟩)⟩

private def block109 : Ticket := .two ⟨⟨12,15,1⟩,
  (.tip ⟨⟨1,2,5⟩, ⟨6,6,1⟩, [(7,2)]⟩)⟩

private def block110 : Ticket := .two ⟨⟨12,15,1⟩,
  (.tip ⟨⟨1,2,3⟩, ⟨2,6,1⟩, []⟩)⟩

private def block111 : Ticket := .two ⟨⟨6,6,7⟩,
  (.tip ⟨⟨8,10,4⟩, ⟨1,2,2⟩, [(7,2), (19,1), (41,1)]⟩)⟩

private def block112 : Ticket := .two ⟨⟨6,6,7⟩,
  (.tip ⟨⟨12,10,4⟩, ⟨4,6,1⟩, [(7,2), (13,1), (73,1)]⟩)⟩

private def block113 : Ticket := .two ⟨⟨9,2,8⟩,
  (.tip ⟨⟨2,2,2⟩, ⟨4,6,1⟩, [(7,2), (13,1), (19,1), (73,1)]⟩)⟩

private def block114 : Ticket := .two ⟨⟨9,2,10⟩,
  (.tip ⟨⟨1,2,1⟩, ⟨4,6,1⟩, [(7,1), (13,1), (19,1), (37,1), (73,1)]⟩)⟩

private def block115 : Ticket := .two ⟨⟨12,15,5⟩,
  (.tip ⟨⟨1,2,3⟩, ⟨4,6,1⟩, [(7,1)]⟩)⟩

private def block116 : Ticket := .two ⟨⟨4,15,5⟩,
  (.tip ⟨⟨2,2,2⟩, ⟨4,6,1⟩, [(13,1)]⟩)⟩

private def block117 : Ticket := .two ⟨⟨12,15,5⟩,
  (.tip ⟨⟨1,2,3⟩, ⟨2,6,1⟩, [(7,1), (13,1)]⟩)⟩

private def block118 : Ticket := .two ⟨⟨9,2,4⟩,
  (.tip ⟨⟨1,2,3⟩, ⟨6,6,1⟩, [(7,2), (19,1), (73,1)]⟩)⟩

private def block119 : Ticket := .two ⟨⟨36,5,13⟩,
  (.y
    (.z
      (.tip ⟨⟨1,2,6⟩, ⟨8,6,3⟩, [(7,1), (11,1), (13,2), (19,1), (37,1), (73,1), (109,1)]⟩)
      (.tip ⟨⟨1,2,6⟩, ⟨4,6,3⟩, [(7,1), (11,1), (13,2), (19,1), (37,1), (61,1), (73,1), (109,1)]⟩))
    (.tip ⟨⟨1,2,5⟩, ⟨2,6,1⟩, [(7,1), (13,1), (19,2), (37,1), (127,1)]⟩))⟩

private def block120 : Ticket := .two ⟨⟨1,2,6⟩,
  (.tip ⟨⟨8,10,4⟩, ⟨6,6,1⟩, [(7,2), (41,1)]⟩)⟩

private def block121 : Ticket := .two ⟨⟨1,2,12⟩,
  (.tip ⟨⟨12,10,4⟩, ⟨6,6,1⟩, [(7,2), (13,1), (19,2), (31,1), (37,1), (73,1)]⟩)⟩

private def block122 : Ticket := .two ⟨⟨45,2,16⟩,
  (.tip ⟨⟨1,2,1⟩, ⟨2,6,1⟩, [(7,1), (19,1), (31,1), (37,1), (73,1), (151,1)]⟩)⟩

private def block123 : Ticket := .two ⟨⟨15,2,16⟩,
  (.tip ⟨⟨1,2,1⟩, ⟨4,6,1⟩, [(7,1), (13,1), (19,1), (31,1), (151,1)]⟩)⟩

private def block124 : Ticket := .two ⟨⟨5,2,6⟩,
  (.tip ⟨⟨2,2,2⟩, ⟨3,2,0⟩, [(31,2), (83,1), (331,1)]⟩)⟩

private def block125 : Ticket := .two ⟨⟨30,6,15⟩,
  (.tip ⟨⟨1,2,3⟩, ⟨1,2,0⟩, [(7,1), (11,1), (31,1), (151,1), (331,1)]⟩)⟩

private def block126 : Ticket := .two ⟨⟨30,6,7⟩,
  (.tip ⟨⟨1,2,3⟩, ⟨1,2,0⟩, [(11,1), (31,1)]⟩)⟩

private def block127 : Ticket := .two ⟨⟨10,6,5⟩,
  (.tip ⟨⟨1,2,1⟩, ⟨1,2,0⟩, [(31,1)]⟩)⟩

private def block128 : Ticket := .two ⟨⟨2,6,1⟩,
  (.tip ⟨⟨3,2,1⟩, ⟨1,2,0⟩, [(13,1)]⟩)⟩

private def block129 : Ticket := .two ⟨⟨1,2,2⟩,
  (.tip ⟨⟨3,2,1⟩, ⟨2,6,0⟩, [(13,1)]⟩)⟩

private def block130 : Ticket := .two ⟨⟨16,15,15⟩,
  (.tip ⟨⟨1,2,7⟩, ⟨6,6,1⟩, [(7,1), (11,1), (17,1), (31,1), (43,1), (257,1)]⟩)⟩

private def block131 : Ticket := .two ⟨⟨8,15,3⟩,
  (.tip ⟨⟨3,2,5⟩, ⟨6,6,1⟩, [(13,1), (17,1)]⟩)⟩

private def block132 : Ticket := .two ⟨⟨3,2,8⟩,
  (.tip ⟨⟨1,2,3⟩, ⟨6,6,1⟩, [(7,2), (19,1), (31,1)]⟩)⟩

private def block133 : Ticket := .two ⟨⟨4,15,7⟩,
  (.tip ⟨⟨6,2,2⟩, ⟨4,6,1⟩, [(7,1)]⟩)⟩

private def block134 : Ticket := .two ⟨⟨5,2,12⟩,
  (.tip ⟨⟨6,2,2⟩, ⟨4,6,1⟩, [(7,2), (13,1), (19,1), (31,1)]⟩)⟩

private def block135 : Ticket := .two ⟨⟨2,6,3⟩,
  (.tip ⟨⟨6,2,2⟩, ⟨1,2,0⟩, [(7,2), (13,1)]⟩)⟩

private def block136 : Ticket := .two ⟨⟨1,2,4⟩,
  (.tip ⟨⟨6,2,2⟩, ⟨2,6,0⟩, [(7,2), (13,1)]⟩)⟩

private def block137 : Ticket := .two ⟨⟨1,2,6⟩,
  (.tip ⟨⟨6,2,2⟩, ⟨2,6,1⟩, [(7,2), (13,1), (19,1)]⟩)⟩

private def block138 : Ticket := .two ⟨⟨1,2,6⟩,
  (.tip ⟨⟨2,2,2⟩, ⟨6,6,0⟩, [(7,1)]⟩)⟩

private def block139 : Ticket := .two ⟨⟨3,2,6⟩,
  (.tip ⟨⟨1,2,3⟩, ⟨6,6,0⟩, [(7,2), (31,1)]⟩)⟩

private def block140 : Ticket := .two ⟨⟨2,6,3⟩,
  (.tip ⟨⟨6,2,4⟩, ⟨6,6,0⟩, [(7,2)]⟩)⟩

private def block141 : Ticket := .two ⟨⟨6,6,3⟩,
  (.tip ⟨⟨3,2,3⟩, ⟨1,2,1⟩, [(7,2), (13,1), (19,1)]⟩)⟩

private def block142 : Ticket := .two ⟨⟨5,2,6⟩,
  (.tip ⟨⟨1,2,1⟩, ⟨2,6,0⟩, [(31,1)]⟩)⟩

private def block143 : Ticket := .two ⟨⟨3,2,4⟩,
  (.tip ⟨⟨1,2,1⟩, ⟨2,6,0⟩, [(7,1)]⟩)⟩

private def block144 : Ticket := .two ⟨⟨1,2,2⟩,
  (.tip ⟨⟨3,2,3⟩, ⟨6,6,0⟩, [(7,2), (13,1)]⟩)⟩

private def block145 : Ticket := .two ⟨⟨9,2,14⟩,
  (.tip ⟨⟨2,2,0⟩, ⟨3,2,1⟩, [(7,1), (19,1), (31,1), (37,1), (73,1)]⟩)⟩

private def block146 : Ticket := .two ⟨⟨6,6,5⟩,
  (.tip ⟨⟨3,2,3⟩, ⟨2,6,0⟩, [(7,1), (13,1)]⟩)⟩

private def block147 : Ticket := .two ⟨⟨2,6,9⟩,
  (.tip ⟨⟨1,2,3⟩, ⟨6,6,0⟩, [(7,1), (31,1)]⟩)⟩

private def block148 : Ticket := .two ⟨⟨8,15,1⟩,
  (.tip ⟨⟨1,2,3⟩, ⟨1,2,1⟩, [(17,1)]⟩)⟩

private def block149 : Ticket := .two ⟨⟨1,2,6⟩,
  (.tip ⟨⟨12,10,2⟩, ⟨1,2,1⟩, [(7,2), (13,1), (19,2), (37,1), (73,1)]⟩)⟩

private def block150 : Ticket := .two ⟨⟨1,2,2⟩,
  (.tip ⟨⟨2,2,0⟩, ⟨1,2,0⟩, []⟩)⟩

private def block151 : Ticket := .two ⟨⟨1,2,4⟩,
  (.tip ⟨⟨1,2,1⟩, ⟨8,6,0⟩, [(13,1)]⟩)⟩

private def block152 : Ticket := .two ⟨⟨1,2,10⟩,
  (.tip ⟨⟨1,2,1⟩, ⟨8,6,1⟩, [(13,1), (79,1), (157,1), (313,1)]⟩)⟩

private def block153 : Ticket := .two ⟨⟨1,2,2⟩,
  (.tip ⟨⟨1,2,1⟩, ⟨4,6,0⟩, []⟩)⟩

private def block154 : Ticket := .two ⟨⟨9,2,8⟩,
  (.tip ⟨⟨3,2,0⟩, ⟨1,2,1⟩, [(7,1), (13,1), (19,1), (37,1), (73,1)]⟩)⟩

private def block155 : Ticket := .two ⟨⟨3,2,2⟩,
  (.tip ⟨⟨3,2,2⟩, ⟨2,6,0⟩, [(7,2), (13,1)]⟩)⟩

private def block156 : Ticket := .two ⟨⟨3,2,6⟩,
  (.tip ⟨⟨2,2,1⟩, ⟨2,6,0⟩, [(7,1)]⟩)⟩

private def block157 : Ticket := .two ⟨⟨6,6,3⟩,
  (.tip ⟨⟨2,2,3⟩, ⟨2,6,0⟩, []⟩)⟩

private def block158 : Ticket := .two ⟨⟨30,6,7⟩,
  (.tip ⟨⟨1,2,6⟩, ⟨2,6,0⟩, [(7,2), (11,1), (83,1), (331,1)]⟩)⟩

private def block159 : Ticket := .two ⟨⟨1,2,6⟩,
  (.tip ⟨⟨6,2,1⟩, ⟨2,6,0⟩, [(7,1)]⟩)⟩

private def block160 : Ticket := .two ⟨⟨12,15,5⟩,
  (.tip ⟨⟨1,2,2⟩, ⟨3,2,1⟩, [(31,1)]⟩)⟩

private def block161 : Ticket := .two ⟨⟨2,6,3⟩,
  (.tip ⟨⟨1,2,2⟩, ⟨8,6,0⟩, []⟩)⟩

private def block162 : Ticket := .two ⟨⟨2,6,7⟩,
  (.tip ⟨⟨1,2,2⟩, ⟨8,6,0⟩, [(7,1), (13,1)]⟩)⟩

private def block163 : Ticket := .two ⟨⟨3,2,10⟩,
  (.tip ⟨⟨12,10,3⟩, ⟨8,6,2⟩, [(7,2), (13,2), (19,1), (73,1), (313,1)]⟩)⟩

private def block164 : Ticket := .two ⟨⟨2,6,9⟩,
  (.tip ⟨⟨12,10,3⟩, ⟨4,6,2⟩, [(7,2), (13,1), (19,1), (73,1)]⟩)⟩

private def block165 : Ticket := .two ⟨⟨10,6,5⟩,
  (.tip ⟨⟨2,2,3⟩, ⟨2,6,0⟩, [(11,1)]⟩)⟩

private def block166 : Ticket := .two ⟨⟨24,3,7⟩,
  (.z
    (.tip ⟨⟨1,2,6⟩, ⟨1,2,2⟩, [(7,2), (11,1), (13,1), (17,1), (19,1), (241,1)]⟩)
    (.tip ⟨⟨6,2,3⟩, ⟨1,2,1⟩, [(7,1), (13,2), (61,1), (241,1)]⟩))⟩

private def block167 : Ticket := .two ⟨⟨8,15,3⟩,
  (.tip ⟨⟨2,2,3⟩, ⟨1,2,1⟩, [(17,1)]⟩)⟩

private def block168 : Ticket := .two ⟨⟨2,6,5⟩,
  (.tip ⟨⟨3,2,2⟩, ⟨2,6,0⟩, [(7,1), (13,1)]⟩)⟩

private def block169 : Ticket := .two ⟨⟨2,6,1⟩,
  (.tip ⟨⟨1,2,2⟩, ⟨2,6,0⟩, []⟩)⟩

private def block170 : Ticket := .two ⟨⟨2,6,9⟩,
  (.tip ⟨⟨1,2,2⟩, ⟨8,6,0⟩, [(7,1), (13,1), (157,1), (313,1)]⟩)⟩

private def block171 : Ticket := .two ⟨⟨12,15,11⟩,
  (.tip ⟨⟨6,2,3⟩, ⟨1,2,1⟩, [(7,1), (13,2), (31,1), (61,1)]⟩)⟩

private def block172 : Ticket := .two ⟨⟨2,6,3⟩,
  (.tip ⟨⟨1,2,2⟩, ⟨4,6,0⟩, [(13,1)]⟩)⟩

private def block173 : Ticket := .two ⟨⟨2,6,5⟩,
  (.tip ⟨⟨6,2,3⟩, ⟨4,6,0⟩, [(7,2), (13,1)]⟩)⟩

private def block174 : Ticket := .two ⟨⟨8,15,7⟩,
  (.tip ⟨⟨6,2,3⟩, ⟨1,2,1⟩, [(7,1), (13,1), (17,1)]⟩)⟩

private def block175 : Ticket := .two ⟨⟨6,6,5⟩,
  (.tip ⟨⟨6,2,3⟩, ⟨1,2,1⟩, [(7,2), (13,1), (19,1)]⟩)⟩

private def block176 : Ticket := .two ⟨⟨2,6,7⟩,
  (.tip ⟨⟨6,2,3⟩, ⟨4,6,0⟩, [(7,1), (13,2)]⟩)⟩

private def block177 : Ticket := .two ⟨⟨1,2,2⟩,
  (.tip ⟨⟨3,2,2⟩, ⟨4,6,0⟩, [(13,2)]⟩)⟩

private def block178 : Ticket := .two ⟨⟨1,2,4⟩,
  (.tip ⟨⟨2,2,1⟩, ⟨4,6,0⟩, []⟩)⟩

private def block179 : Ticket := .two ⟨⟨12,15,1⟩,
  (.tip ⟨⟨1,2,2⟩, ⟨1,2,1⟩, [(13,1)]⟩)⟩

private def block180 : Ticket := .two ⟨⟨45,2,16⟩,
  (.tip ⟨⟨1,2,0⟩, ⟨1,2,1⟩, [(7,1), (19,1), (31,1), (151,1), (631,1)]⟩)⟩

private def block181 : Ticket := .two ⟨⟨45,2,10⟩,
  (.tip ⟨⟨1,2,0⟩, ⟨1,2,1⟩, [(7,1), (19,1), (37,1), (73,1), (151,1)]⟩)⟩

private def block182 : Ticket := .two ⟨⟨9,2,4⟩,
  (.tip ⟨⟨1,2,0⟩, ⟨1,2,1⟩, [(19,1), (37,1), (73,1)]⟩)⟩

private def block183 : Ticket := .two ⟨⟨1,2,4⟩,
  (.tip ⟨⟨1,2,2⟩, ⟨6,6,0⟩, [(7,1)]⟩)⟩

private def block184 : Ticket := .two ⟨⟨1,2,0⟩,
  (.tip ⟨⟨1,2,0⟩, ⟨1,2,0⟩, []⟩)⟩

private def block185 : Ticket := .two ⟨⟨45,2,29⟩,
  (.tip ⟨⟨1,2,2⟩, ⟨2,6,1⟩, [(7,1), (31,1), (37,1), (47,1), (73,1), (79,1), (151,1), (631,1), (23311,1)]⟩)⟩

private def block186 : Ticket := .two ⟨⟨36,5,2⟩,
  (.y
    (.tip ⟨⟨1,2,4⟩, ⟨1,2,1⟩, [(7,2), (13,1), (37,1)]⟩)
    (.tip ⟨⟨1,2,3⟩, ⟨1,2,1⟩, [(13,1), (37,1)]⟩))⟩

private def block187 : Ticket := .five ⟨⟨16,3,3⟩,
  (.y
    (.z
      (.y
        (.y
          (.y
            (.y
              (.y
                (.tip ⟨⟨4,15,17⟩, ⟨8,10,4⟩, [(13,1), (383,1), (11489,1)]⟩)
                (.tip ⟨⟨4,15,11⟩, ⟨8,10,4⟩, [(13,1), (41,1), (11489,1)]⟩))
              (.tip ⟨⟨3,2,20⟩, ⟨8,10,4⟩, [(7,1), (13,1), (17,1), (79,1), (157,1), (313,1), (11489,1)]⟩))
            (.tip ⟨⟨4,15,19⟩, ⟨8,10,4⟩, [(13,1), (157,1), (313,1), (383,1), (11489,1)]⟩))
          (.tip ⟨⟨3,2,16⟩, ⟨8,10,4⟩, [(7,3), (13,1), (17,1), (41,1), (313,1)]⟩))
        (.tip ⟨⟨1,2,17⟩, ⟨8,10,4⟩, [(13,1), (17,1), (79,1), (157,1), (313,1), (11489,1)]⟩))
      (.y
        (.tip ⟨⟨1,2,16⟩, ⟨4,10,4⟩, [(13,1), (17,1), (79,1), (157,1), (313,1), (11489,1)]⟩)
        (.tip ⟨⟨1,2,19⟩, ⟨4,10,4⟩, [(7,1), (13,1), (17,1), (79,1), (157,1), (313,1), (11489,1)]⟩)))
    (.tip ⟨⟨4,15,13⟩, ⟨1,2,5⟩, [(13,1), (17,1), (79,1), (157,1), (313,1), (11489,1)]⟩))⟩

private def block188 : Ticket := .two ⟨⟨45,2,18⟩,
  (.tip ⟨⟨1,2,1⟩, ⟨2,6,0⟩, [(7,1), (31,1), (37,1), (73,1), (151,1), (23311,1)]⟩)⟩

private def block189 : Ticket := .two ⟨⟨12,15,3⟩,
  (.tip ⟨⟨3,2,3⟩, ⟨1,2,1⟩, [(7,1), (13,2)]⟩)⟩

private def block190 : Ticket := .two ⟨⟨9,2,6⟩,
  (.tip ⟨⟨1,2,1⟩, ⟨2,6,0⟩, [(7,1), (37,1), (73,1)]⟩)⟩

private def block191 : Ticket := .two ⟨⟨2,6,5⟩,
  (.tip ⟨⟨1,2,2⟩, ⟨8,6,0⟩, [(13,1), (313,1)]⟩)⟩

private def block192 : Ticket := .two ⟨⟨12,3,3⟩,
  (.z (.tip ⟨⟨1,2,3⟩, ⟨1,2,2⟩, [(7,2), (13,1), (19,1)]⟩) (.tip ⟨⟨2,2,2⟩, ⟨1,2,1⟩, [(13,1)]⟩))⟩

private def block193 : Ticket := .two ⟨⟨2,6,3⟩,
  (.tip ⟨⟨2,2,2⟩, ⟨2,6,0⟩, []⟩)⟩

private def block194 : Ticket := .two ⟨⟨9,2,8⟩,
  (.tip ⟨⟨1,2,1⟩, ⟨2,6,1⟩, [(7,1), (19,1), (37,1), (73,1)]⟩)⟩

private def block195 : Ticket := .two ⟨⟨24,3,5⟩,
  (.z
    (.tip ⟨⟨1,2,5⟩, ⟨1,2,2⟩, [(7,2), (13,1), (17,1), (19,1), (241,1)]⟩)
    (.tip ⟨⟨2,2,4⟩, ⟨1,2,1⟩, [(13,1), (17,1), (241,1)]⟩))⟩

private def block196 : Ticket := .two ⟨⟨4,15,5⟩,
  (.tip ⟨⟨1,2,1⟩, ⟨3,2,1⟩, [(31,1)]⟩)⟩

private def block197 : Ticket := .two ⟨⟨12,15,9⟩,
  (.tip ⟨⟨3,2,3⟩, ⟨1,2,1⟩, [(7,1), (13,2), (31,1), (61,1)]⟩)⟩

private def block198 : Ticket := .two ⟨⟨9,2,12⟩,
  (.tip ⟨⟨1,2,0⟩, ⟨3,2,1⟩, [(7,1), (19,1), (31,1), (37,1), (73,1)]⟩)⟩

private def block199 : Ticket := .two ⟨⟨18,2,3⟩,
  (.y (.tip ⟨⟨1,2,4⟩, ⟨2,6,1⟩, [(19,1)]⟩) (.tip ⟨⟨1,2,3⟩, ⟨1,2,0⟩, [(7,1)]⟩))⟩

private def block200 : Ticket := .two ⟨⟨6,6,5⟩,
  (.tip ⟨⟨2,2,2⟩, ⟨1,2,0⟩, [(7,1)]⟩)⟩

private def block201 : Ticket := .two ⟨⟨30,6,3⟩,
  (.tip ⟨⟨3,2,3⟩, ⟨1,2,0⟩, [(11,1), (13,1)]⟩)⟩

private def block202 : Ticket := .two ⟨⟨5,2,0⟩,
  (.tip ⟨⟨1,2,1⟩, ⟨3,2,0⟩, [(31,2)]⟩)⟩

private def block203 : Ticket := .two ⟨⟨5,2,2⟩,
  (.tip ⟨⟨1,2,1⟩, ⟨3,2,0⟩, [(31,2), (331,1)]⟩)⟩

private def block204 : Ticket := .two ⟨⟨6,6,1⟩,
  (.tip ⟨⟨3,2,3⟩, ⟨1,2,0⟩, [(7,2), (13,1)]⟩)⟩

private def block205 : Ticket := .two ⟨⟨30,6,17⟩,
  (.tip ⟨⟨1,2,3⟩, ⟨1,2,1⟩, [(7,1), (11,1), (19,1), (31,1), (151,1), (331,1)]⟩)⟩

private def block206 : Ticket := .two ⟨⟨48,15,11⟩,
  (.tip ⟨⟨1,2,5⟩, ⟨1,2,1⟩, [(7,1), (13,1), (17,1), (43,1), (97,1), (241,1), (257,1), (673,1)]⟩)⟩

private def block207 : Ticket := .two ⟨⟨16,15,3⟩,
  (.tip ⟨⟨2,2,2⟩, ⟨1,2,1⟩, [(257,1)]⟩)⟩

private def block208 : Ticket := .two ⟨⟨8,15,7⟩,
  (.tip ⟨⟨3,2,3⟩, ⟨3,2,1⟩, [(13,1), (17,1), (31,1)]⟩)⟩

private def block209 : Ticket := .two ⟨⟨4,15,3⟩,
  (.tip ⟨⟨3,2,3⟩, ⟨4,6,1⟩, [(13,2), (61,1)]⟩)⟩

private def block210 : Ticket := .two ⟨⟨16,15,5⟩,
  (.tip ⟨⟨1,2,5⟩, ⟨2,6,1⟩, [(17,1), (43,1), (257,1)]⟩)⟩

private def block211 : Ticket := .two ⟨⟨16,15,13⟩,
  (.tip ⟨⟨6,2,6⟩, ⟨2,6,1⟩, [(7,1), (11,1), (13,1), (17,1), (43,1), (257,1)]⟩)⟩

private def block212 : Ticket := .two ⟨⟨24,5,9⟩,
  (.y
    (.tip ⟨⟨1,2,5⟩, ⟨3,2,2⟩, [(7,2), (13,1), (17,1), (19,1), (31,1)]⟩)
    (.tip ⟨⟨1,2,6⟩, ⟨2,6,1⟩, [(7,1), (11,1), (13,1), (17,1), (241,1)]⟩))⟩

private def block213 : Ticket := .two ⟨⟨6,6,7⟩,
  (.tip ⟨⟨5,2,5⟩, ⟨4,6,1⟩, [(7,2), (11,1), (13,1), (19,1)]⟩)⟩

private def block214 : Ticket := .two ⟨⟨1,2,18⟩,
  (.tip ⟨⟨24,10,0⟩, ⟨3,2,2⟩, [(7,1), (13,1), (19,1), (31,1), (37,1), (73,1), (6481,1)]⟩)⟩

private def block215 : Ticket := .three ⟨⟨24,2,0⟩,
  (.z
    (.tip ⟨⟨1,2,13⟩, ⟨1,2,2⟩, [(7,1), (13,1), (19,1), (37,1), (73,1), (6481,1)]⟩)
    (.tip ⟨⟨1,2,7⟩, ⟨1,2,1⟩, [(7,1)]⟩))⟩

private def block216 : Ticket := .two ⟨⟨18,2,2⟩,
  (.y
    (.tip ⟨⟨1,2,4⟩, ⟨1,2,0⟩, [(19,2), (37,1), (73,1)]⟩)
    (.tip ⟨⟨1,2,3⟩, ⟨1,2,0⟩, [(37,1), (73,1)]⟩))⟩

private def block217 : Ticket := .three ⟨⟨16,5,4⟩,
  (.y
    (.tip ⟨⟨1,2,8⟩, ⟨2,6,1⟩, [(17,1), (41,1)]⟩)
    (.tip ⟨⟨1,2,11⟩, ⟨1,2,2⟩, [(7,2), (17,1), (19,1), (41,1), (97,1), (193,1)]⟩))⟩

private def block218 : Ticket := .two ⟨⟨1,2,16⟩,
  (.tip ⟨⟨12,10,0⟩, ⟨3,2,2⟩, [(7,1), (13,1), (19,1), (31,1), (37,1), (73,1)]⟩)⟩

private def block219 : Ticket := .three ⟨⟨12,2,0⟩,
  (.z
    (.tip ⟨⟨1,2,11⟩, ⟨1,2,2⟩, [(7,1), (13,1), (19,1), (37,1), (73,1)]⟩)
    (.tip ⟨⟨1,2,3⟩, ⟨1,2,1⟩, []⟩))⟩

private def block220 : Ticket := .two ⟨⟨144,1,7⟩,
  (.y
    (.z
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,3⟩, [(7,1), (19,1), (109,1), (257,1)]⟩)
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,2⟩, [(7,1), (13,1), (19,1), (257,1)]⟩))
    (.z
      (.tip ⟨⟨1,2,3⟩, ⟨1,2,3⟩, [(7,1), (13,1), (19,1), (109,1)]⟩)
      (.tip ⟨⟨1,2,5⟩, ⟨1,2,2⟩, [(7,1), (13,1), (17,1), (19,1)]⟩)))⟩

private def block221 : Ticket := .two ⟨⟨90,1,18⟩,
  (.y
    (.z
      (.tip ⟨⟨1,2,3⟩, ⟨1,2,1⟩, [(7,1), (19,1), (31,1), (73,1), (151,1), (23311,1)]⟩)
      (.tip ⟨⟨1,2,3⟩, ⟨1,2,0⟩, [(7,1), (31,1), (151,1), (631,1), (23311,1)]⟩))
    (.z
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,0⟩, [(7,1), (11,1), (31,1), (73,1), (151,1), (23311,1)]⟩)
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,1⟩, [(7,1), (11,1), (19,1), (31,1), (151,1), (631,1)]⟩)))⟩

private def block222 : Ticket := .two ⟨⟨180,1,1⟩,
  (.y
    (.z (.tip ⟨⟨1,2,4⟩, ⟨1,2,3⟩, [(7,2), (11,2), (109,1)]⟩) (.tip ⟨⟨1,2,4⟩, ⟨1,2,2⟩, [(41,1)]⟩))
    (.z (.tip ⟨⟨1,2,3⟩, ⟨1,2,3⟩, [(109,1)]⟩) (.tip ⟨⟨1,2,3⟩, ⟨1,2,2⟩, [(13,1)]⟩)))⟩

private def block223 : Ticket := .two ⟨⟨180,1,30⟩,
  (.y
    (.z
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,3⟩, [(7,1), (11,1), (13,1), (19,1), (31,1), (37,1), (61,1), (73,1), (151,1), (181,1), (331,1), (631,1), (1321,1), (23311,1)]⟩)
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,4⟩, [(7,1), (11,1), (13,1), (19,1), (31,1), (37,1), (61,1), (73,1), (109,1), (151,1), (181,1), (331,1), (631,1), (23311,1)]⟩))
    (.z
      (.tip ⟨⟨1,2,5⟩, ⟨1,2,3⟩, [(7,1), (11,1), (13,1), (19,1), (31,1), (37,1), (41,1), (61,1), (73,1), (151,1), (181,1), (331,1), (631,1), (23311,1)]⟩)
      (.tip ⟨⟨1,2,5⟩, ⟨1,2,4⟩, [(7,1), (11,1), (13,1), (19,1), (31,1), (37,1), (41,1), (61,1), (73,1), (109,1), (151,1), (331,1), (631,1), (23311,1)]⟩)))⟩

private def block224 : Ticket := .two ⟨⟨180,1,25⟩,
  (.y
    (.z
      (.tip ⟨⟨1,2,5⟩, ⟨1,2,4⟩, [(7,1), (11,1), (13,1), (19,1), (31,1), (41,1), (109,1), (151,1), (631,1), (23311,1)]⟩)
      (.tip ⟨⟨1,2,5⟩, ⟨1,2,3⟩, [(7,1), (11,1), (19,1), (31,1), (41,1), (151,1), (331,1), (631,1), (23311,1)]⟩))
    (.z
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,4⟩, [(7,1), (11,1), (19,1), (31,1), (109,1), (151,1), (331,1), (631,1), (23311,1)]⟩)
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,3⟩, [(7,1), (11,1), (13,1), (19,1), (31,1), (151,1), (331,1), (631,1), (23311,1)]⟩)))⟩

private def block225 : Ticket := .two ⟨⟨180,1,23⟩,
  (.y
    (.z
      (.tip ⟨⟨1,2,5⟩, ⟨1,2,2⟩, [(7,1), (11,1), (31,1), (41,1), (151,1), (331,1), (631,1), (23311,1)]⟩)
      (.tip ⟨⟨1,2,5⟩, ⟨1,2,3⟩, [(7,1), (11,1), (19,1), (31,1), (41,1), (151,1), (631,1), (23311,1)]⟩))
    (.z
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,2⟩, [(7,1), (11,1), (13,1), (31,1), (151,1), (331,1), (631,1), (23311,1)]⟩)
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,3⟩, [(7,1), (11,1), (13,1), (19,1), (31,1), (151,1), (631,1), (23311,1)]⟩)))⟩

private def block226 : Ticket := .two ⟨⟨180,1,2⟩,
  (.y
    (.z (.tip ⟨⟨1,2,3⟩, ⟨1,2,2⟩, [(331,1)]⟩) (.tip ⟨⟨1,2,3⟩, ⟨1,2,3⟩, [(19,1)]⟩))
    (.z (.tip ⟨⟨1,2,4⟩, ⟨1,2,3⟩, [(41,1), (109,1)]⟩) (.tip ⟨⟨1,2,4⟩, ⟨1,2,2⟩, [(11,1)]⟩)))⟩

private def block227 : Ticket := .two ⟨⟨90,1,19⟩,
  (.y
    (.z
      (.tip ⟨⟨1,2,3⟩, ⟨1,2,0⟩, [(7,1), (31,1), (73,1), (151,1), (631,1), (23311,1)]⟩)
      (.tip ⟨⟨1,2,3⟩, ⟨1,2,1⟩, [(7,1), (19,1), (31,1), (151,1), (331,1), (23311,1)]⟩))
    (.z
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,0⟩, [(7,1), (11,1), (31,1), (151,1), (331,1), (23311,1)]⟩)
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,1⟩, [(7,1), (11,1), (19,1), (31,1), (151,1), (23311,1)]⟩)))⟩

private def block228 : Ticket := .two ⟨⟨90,1,6⟩,
  (.y
    (.z
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,0⟩, [(11,1), (23311,1)]⟩)
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,1⟩, [(11,1), (19,1), (331,1)]⟩))
    (.z
      (.tip ⟨⟨1,2,3⟩, ⟨1,2,1⟩, [(19,1), (23311,1)]⟩)
      (.tip ⟨⟨1,2,3⟩, ⟨1,2,0⟩, [(7,1), (151,1)]⟩)))⟩

private def block229 : Ticket := .two ⟨⟨90,1,15⟩,
  (.y
    (.z
      (.tip ⟨⟨1,2,3⟩, ⟨1,2,1⟩, [(7,1), (19,1), (31,1), (73,1), (23311,1)]⟩)
      (.tip ⟨⟨1,2,3⟩, ⟨1,2,0⟩, [(7,1), (31,1), (151,1), (23311,1)]⟩))
    (.z
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,0⟩, [(7,1), (11,1), (31,1), (73,1), (23311,1)]⟩)
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,1⟩, [(7,1), (11,1), (19,1), (31,1), (151,1)]⟩)))⟩

private def block230 : Ticket := .two ⟨⟨90,1,14⟩,
  (.y
    (.z
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,0⟩, [(7,1), (11,1), (31,1), (23311,1)]⟩)
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,1⟩, [(7,1), (11,1), (19,1), (31,1), (331,1)]⟩))
    (.z
      (.tip ⟨⟨1,2,3⟩, ⟨1,2,1⟩, [(7,1), (19,1), (31,1), (23311,1)]⟩)
      (.tip ⟨⟨1,2,3⟩, ⟨1,2,0⟩, [(7,1), (31,1), (151,1), (631,1)]⟩)))⟩

private def block231 : Ticket := .two ⟨⟨90,1,12⟩,
  (.y
    (.z
      (.tip ⟨⟨1,2,3⟩, ⟨1,2,0⟩, [(7,1), (31,1), (23311,1)]⟩)
      (.tip ⟨⟨1,2,3⟩, ⟨1,2,1⟩, [(7,1), (19,1), (31,1), (331,1)]⟩))
    (.z
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,0⟩, [(7,1), (11,1), (31,1), (331,1)]⟩)
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,1⟩, [(7,1), (11,1), (19,1), (31,1)]⟩)))⟩

private def block232 : Ticket := .two ⟨⟨90,1,10⟩,
  (.y
    (.z
      (.tip ⟨⟨1,2,3⟩, ⟨1,2,0⟩, [(7,1), (31,1), (331,1)]⟩)
      (.tip ⟨⟨1,2,3⟩, ⟨1,2,1⟩, [(7,1), (19,1), (31,1)]⟩))
    (.z
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,1⟩, [(7,1), (11,1), (19,1), (151,1)]⟩)
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,0⟩, [(7,1), (11,1), (31,1)]⟩)))⟩

private def block233 : Ticket := .two ⟨⟨90,1,9⟩,
  (.y
    (.z
      (.tip ⟨⟨1,2,3⟩, ⟨1,2,1⟩, [(7,1), (19,1), (23311,1)]⟩)
      (.tip ⟨⟨1,2,3⟩, ⟨1,2,0⟩, [(31,1), (23311,1)]⟩))
    (.z
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,0⟩, [(7,1), (11,1), (23311,1)]⟩)
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,1⟩, [(11,1), (19,1), (31,1)]⟩)))⟩

private def block234 : Ticket := .two ⟨⟨90,1,7⟩,
  (.y
    (.z
      (.tip ⟨⟨1,2,3⟩, ⟨1,2,0⟩, [(7,1), (23311,1)]⟩)
      (.tip ⟨⟨1,2,3⟩, ⟨1,2,1⟩, [(19,1), (31,1)]⟩))
    (.z
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,1⟩, [(7,1), (11,1), (19,1)]⟩)
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,0⟩, [(11,1), (31,1)]⟩)))⟩

private def block235 : Ticket := .two ⟨⟨60,1,4⟩,
  (.y
    (.z
      (.tip ⟨⟨1,2,3⟩, ⟨1,2,3⟩, [(7,2), (13,1), (19,1), (61,1)]⟩)
      (.tip ⟨⟨1,2,3⟩, ⟨1,2,2⟩, [(7,1), (41,1)]⟩))
    (.z
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,3⟩, [(7,2), (13,1), (19,1), (41,1)]⟩)
      (.tip ⟨⟨1,2,2⟩, ⟨1,2,2⟩, [(7,1), (13,1)]⟩)))⟩

private def block236 : Ticket := .two ⟨⟨60,1,20⟩,
  (.y
    (.z
      (.tip ⟨⟨1,2,3⟩, ⟨1,2,3⟩, [(7,1), (11,1), (13,1), (19,1), (31,1), (61,1), (151,1), (331,1), (1321,1)]⟩)
      (.tip ⟨⟨1,2,5⟩, ⟨1,2,2⟩, [(7,1), (11,1), (13,1), (31,1), (41,1), (61,1), (83,1), (151,1), (331,1)]⟩))
    (.z
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,2⟩, [(7,1), (11,1), (13,1), (31,1), (61,1), (83,1), (151,1), (331,1), (1321,1)]⟩)
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,3⟩, [(7,1), (11,1), (13,1), (19,1), (31,1), (41,1), (61,1), (151,1), (331,1)]⟩)))⟩

private def block237 : Ticket := .two ⟨⟨60,1,16⟩,
  (.y
    (.z
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,2⟩, [(7,1), (11,1), (13,1), (31,1), (41,1), (61,1), (151,1)]⟩)
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,3⟩, [(7,1), (11,1), (19,1), (31,1), (41,1), (151,1)]⟩))
    (.z
      (.tip ⟨⟨1,2,3⟩, ⟨1,2,2⟩, [(7,1), (11,1), (13,1), (31,1), (151,1), (331,1)]⟩)
      (.tip ⟨⟨1,2,3⟩, ⟨1,2,3⟩, [(7,1), (11,1), (13,1), (19,1), (31,1), (151,1)]⟩)))⟩

private def block238 : Ticket := .two ⟨⟨60,1,18⟩,
  (.y
    (.z
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,2⟩, [(7,1), (11,1), (13,1), (31,1), (41,1), (61,1), (151,1), (331,1)]⟩)
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,3⟩, [(7,1), (11,1), (13,1), (19,1), (31,1), (41,1), (61,1), (151,1)]⟩))
    (.z
      (.tip ⟨⟨1,2,3⟩, ⟨1,2,2⟩, [(7,1), (11,1), (13,1), (31,1), (61,1), (151,1), (331,1), (1321,1)]⟩)
      (.tip ⟨⟨1,2,3⟩, ⟨1,2,3⟩, [(7,1), (11,1), (13,1), (19,1), (31,1), (151,1), (331,1)]⟩)))⟩

private def block239 : Ticket := .two ⟨⟨60,1,21⟩,
  (.y
    (.z
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,2⟩, [(7,1), (11,1), (13,1), (31,1), (61,1), (83,1), (151,1), (331,1), (661,1), (1321,1)]⟩)
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,3⟩, [(7,1), (11,1), (13,1), (19,1), (31,1), (41,1), (61,1), (151,1), (331,1), (1321,1)]⟩))
    (.z
      (.tip ⟨⟨1,2,5⟩, ⟨1,2,2⟩, [(7,1), (11,1), (13,1), (31,1), (41,1), (61,1), (83,1), (151,1), (331,1), (1321,1)]⟩)
      (.tip ⟨⟨1,2,5⟩, ⟨1,2,3⟩, [(7,1), (11,1), (13,1), (19,1), (31,1), (41,1), (83,1), (151,1), (331,1)]⟩)))⟩

private def block240 : Ticket := .two ⟨⟨60,1,19⟩,
  (.y
    (.z
      (.tip ⟨⟨1,2,5⟩, ⟨1,2,2⟩, [(7,1), (11,1), (13,1), (31,1), (41,1), (83,1), (151,1), (331,1)]⟩)
      (.tip ⟨⟨1,2,3⟩, ⟨1,2,3⟩, [(7,1), (11,1), (13,1), (19,1), (31,1), (61,1), (151,1), (331,1)]⟩))
    (.z
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,2⟩, [(7,1), (11,1), (13,1), (31,1), (41,1), (61,1), (151,1), (331,1), (1321,1)]⟩)
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,3⟩, [(7,1), (11,1), (13,1), (19,1), (31,1), (41,1), (151,1), (331,1)]⟩)))⟩

private def block241 : Ticket := .two ⟨⟨45,1,24⟩,
  (.y
    (.z
      (.tip ⟨⟨1,2,0⟩, ⟨1,2,1⟩, [(7,1), (31,1), (37,1), (73,1), (79,1), (151,1), (631,1), (23311,1)]⟩)
      (.tip ⟨⟨1,2,0⟩, ⟨1,2,2⟩, [(7,1), (19,1), (31,1), (79,1), (151,1), (631,1), (23311,1)]⟩))
    (.z
      (.tip ⟨⟨1,2,1⟩, ⟨1,2,0⟩, [(7,1), (31,1), (37,1), (47,1), (73,1), (151,1), (631,1), (23311,1)]⟩)
      (.tip ⟨⟨1,2,1⟩, ⟨1,2,1⟩, [(7,1), (19,1), (31,1), (47,1), (151,1), (631,1), (23311,1)]⟩)))⟩

private def block242 : Ticket := .two ⟨⟨45,1,22⟩,
  (.y
    (.z
      (.tip ⟨⟨1,2,0⟩, ⟨1,2,2⟩, [(7,1), (19,1), (31,1), (37,1), (73,1), (79,1), (151,1), (631,1)]⟩)
      (.tip ⟨⟨1,2,0⟩, ⟨1,2,1⟩, [(7,1), (31,1), (79,1), (151,1), (631,1), (23311,1)]⟩))
    (.z
      (.tip ⟨⟨1,2,1⟩, ⟨1,2,1⟩, [(7,1), (19,1), (31,1), (47,1), (73,1), (151,1), (23311,1)]⟩)
      (.tip ⟨⟨1,2,1⟩, ⟨1,2,0⟩, [(7,1), (31,1), (47,1), (151,1), (631,1), (23311,1)]⟩)))⟩

private def block243 : Ticket := .three ⟨⟨48,1,4⟩,
  (.y
    (.z
      (.tip ⟨⟨1,2,10⟩, ⟨1,2,2⟩, [(11,1), (17,1), (41,1), (769,1)]⟩)
      (.tip ⟨⟨1,2,8⟩, ⟨1,2,1⟩, [(7,2), (13,1), (17,1), (41,1)]⟩))
    (.z
      (.tip ⟨⟨1,2,13⟩, ⟨1,2,2⟩, [(7,1), (11,1), (17,1), (41,1), (769,1)]⟩)
      (.tip ⟨⟨1,2,7⟩, ⟨1,2,1⟩, [(7,2), (17,1), (41,1)]⟩)))⟩

private def block244 : Ticket := .two ⟨⟨45,1,20⟩,
  (.y
    (.z
      (.tip ⟨⟨1,2,1⟩, ⟨1,2,1⟩, [(7,1), (19,1), (31,1), (37,1), (47,1), (73,1), (23311,1)]⟩)
      (.tip ⟨⟨1,2,1⟩, ⟨1,2,0⟩, [(7,1), (31,1), (47,1), (73,1), (151,1), (23311,1)]⟩))
    (.z
      (.tip ⟨⟨1,2,0⟩, ⟨1,2,1⟩, [(7,1), (19,1), (31,1), (151,1), (631,1), (23311,1)]⟩)
      (.tip ⟨⟨1,2,0⟩, ⟨1,2,2⟩, [(7,1), (19,1), (31,1), (79,1), (151,1), (631,1)]⟩)))⟩

private def block245 : Ticket := .three ⟨⟨48,1,0⟩,
  (.y
    (.z (.tip ⟨⟨1,2,6⟩, ⟨1,2,2⟩, [(769,1)]⟩) (.tip ⟨⟨1,2,8⟩, ⟨1,2,1⟩, [(7,1)]⟩))
    (.z (.tip ⟨⟨1,2,9⟩, ⟨1,2,2⟩, [(7,1), (769,1)]⟩) (.tip ⟨⟨1,2,5⟩, ⟨1,2,1⟩, []⟩)))⟩

private def block246 : Ticket := .two ⟨⟨36,1,6⟩,
  (.y
    (.z
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,2⟩, [(7,2), (13,1), (19,3), (37,1), (181,1)]⟩)
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,3⟩, [(11,1), (13,1), (19,1), (109,1)]⟩))
    (.z
      (.tip ⟨⟨1,2,3⟩, ⟨1,2,3⟩, [(7,1), (19,1), (109,1)]⟩)
      (.tip ⟨⟨1,2,3⟩, ⟨1,2,2⟩, [(7,1), (13,1), (19,1)]⟩)))⟩

private def block247 : Ticket := .two ⟨⟨36,1,5⟩,
  (.y
    (.z
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,2⟩, [(7,2), (13,1), (19,3), (37,1)]⟩)
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,3⟩, [(11,1), (19,1), (109,1)]⟩))
    (.z
      (.tip ⟨⟨1,2,3⟩, ⟨1,2,1⟩, [(7,1), (13,1), (37,1)]⟩)
      (.tip ⟨⟨1,2,3⟩, ⟨1,2,2⟩, [(7,1), (19,1)]⟩)))⟩

private def block248 : Ticket := .two ⟨⟨36,1,4⟩,
  (.y
    (.z
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,3⟩, [(7,2), (13,1), (19,1), (109,1)]⟩)
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,2⟩, [(7,2), (13,1), (19,1), (37,1)]⟩))
    (.z
      (.tip ⟨⟨1,2,3⟩, ⟨1,2,2⟩, [(13,1), (19,1), (37,1)]⟩)
      (.tip ⟨⟨1,2,3⟩, ⟨1,2,1⟩, [(7,1), (13,1)]⟩)))⟩

private def block249 : Ticket := .two ⟨⟨36,1,3⟩,
  (.y
    (.z
      (.y (.tip ⟨⟨2,2,5⟩, ⟨1,2,1⟩, [(7,2), (13,1), (19,2)]⟩) (.tip ⟨⟨2,2,3⟩, ⟨1,2,1⟩, [(13,1)]⟩))
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,2⟩, [(11,1), (109,1)]⟩))
    (.z (.tip ⟨⟨1,2,3⟩, ⟨1,2,2⟩, [(13,1), (19,1)]⟩) (.tip ⟨⟨1,2,3⟩, ⟨1,2,1⟩, [(7,1)]⟩)))⟩

private def block250 : Ticket := .three ⟨⟨30,1,3⟩,
  (.y
    (.z
      (.tip ⟨⟨1,2,8⟩, ⟨1,2,1⟩, [(7,2), (11,1), (13,1), (19,1), (31,2), (61,1)]⟩)
      (.tip ⟨⟨1,2,6⟩, ⟨1,2,0⟩, [(7,2), (11,1), (13,1), (31,2), (61,1)]⟩))
    (.z
      (.y
        (.y
          (.y
            (.y
              (.y
                (.y
                  (.tip ⟨⟨8,15,12⟩, ⟨1,2,1⟩, [(7,1), (13,1), (17,1), (31,1)]⟩)
                  (.tip ⟨⟨8,15,8⟩, ⟨1,2,1⟩, [(17,1), (31,1)]⟩))
                (.tip ⟨⟨12,15,16⟩, ⟨1,2,1⟩, [(7,1), (11,1), (31,1), (271,1)]⟩))
              (.tip ⟨⟨12,15,4⟩, ⟨1,2,1⟩, [(11,1)]⟩))
            (.tip ⟨⟨3,2,11⟩, ⟨1,2,1⟩, [(7,2), (11,1), (13,1), (19,1), (31,2), (61,1), (331,1), (4561,1)]⟩))
          (.tip ⟨⟨3,2,9⟩, ⟨1,2,1⟩, [(7,2), (11,1), (13,1), (19,1), (31,2), (61,1), (4561,1)]⟩))
        (.tip ⟨⟨2,6,12⟩, ⟨1,2,1⟩, [(7,2), (11,1), (13,1), (19,1), (31,1)]⟩))
      (.tip ⟨⟨1,2,17⟩, ⟨1,2,0⟩, [(7,1), (11,1), (17,1), (31,1), (271,1)]⟩)))⟩

private def block251 : Ticket := .three ⟨⟨30,1,2⟩,
  (.y
    (.z
      (.tip ⟨⟨1,2,12⟩, ⟨1,2,1⟩, [(7,2), (11,1), (13,1), (19,1), (31,1)]⟩)
      (.tip ⟨⟨1,2,10⟩, ⟨1,2,0⟩, [(7,2), (11,1), (13,1), (31,1)]⟩))
    (.z
      (.tip ⟨⟨1,2,7⟩, ⟨1,2,1⟩, [(7,2), (11,1), (13,1), (19,1)]⟩)
      (.tip ⟨⟨1,2,5⟩, ⟨1,2,0⟩, [(7,2), (11,1), (13,1)]⟩)))⟩

private def block252 : Ticket := .five ⟨⟨18,1,0⟩,
  (.y
    (.z (.tip ⟨⟨1,2,8⟩, ⟨1,2,4⟩, [(7,1), (19,2), (5167,1)]⟩) (.tip ⟨⟨1,2,4⟩, ⟨1,2,3⟩, [(7,1)]⟩))
    (.z (.tip ⟨⟨1,2,5⟩, ⟨1,2,4⟩, [(19,2), (5167,1)]⟩) (.tip ⟨⟨1,2,1⟩, ⟨1,2,3⟩, []⟩)))⟩

private def block253 : Ticket := .two ⟨⟨30,1,13⟩,
  (.y
    (.z
      (.tip ⟨⟨1,2,2⟩, ⟨1,2,0⟩, [(7,1), (31,1), (151,1), (331,1)]⟩)
      (.tip ⟨⟨1,2,2⟩, ⟨1,2,1⟩, [(7,1), (19,1), (31,1), (151,1)]⟩))
    (.z
      (.tip ⟨⟨1,2,5⟩, ⟨1,2,1⟩, [(7,2), (11,1), (19,1), (31,1), (83,1), (331,1)]⟩)
      (.tip ⟨⟨1,2,3⟩, ⟨1,2,0⟩, [(7,1), (11,1), (31,1), (151,1)]⟩)))⟩

private def block254 : Ticket := .two ⟨⟨30,1,8⟩,
  (.y
    (.z
      (.tip ⟨⟨1,2,5⟩, ⟨1,2,1⟩, [(7,2), (11,1), (19,1), (83,1), (331,1)]⟩)
      (.tip ⟨⟨1,2,3⟩, ⟨1,2,0⟩, [(7,1), (11,1), (151,1)]⟩))
    (.z
      (.tip ⟨⟨1,2,2⟩, ⟨1,2,1⟩, [(7,1), (19,1), (151,1)]⟩)
      (.tip ⟨⟨1,2,2⟩, ⟨1,2,0⟩, [(7,1), (31,1)]⟩)))⟩

private def block255 : Ticket := .five ⟨⟨45,1,4⟩,
  (.y
    (.z
      (.y
        (.y
          (.tip ⟨⟨2,6,23⟩, ⟨1,2,6⟩, [(7,3), (11,1), (19,1), (31,1), (71,1), (83,1), (181,1), (293,1), (829,1), (1171,1)]⟩)
          (.tip ⟨⟨2,6,17⟩, ⟨1,2,6⟩, [(7,3), (11,1), (19,1), (71,1), (83,1), (293,1), (829,1), (1171,1)]⟩))
        (.tip ⟨⟨3,2,20⟩, ⟨1,2,4⟩, [(7,3), (11,1), (19,1), (31,1), (71,1), (83,1), (181,1), (829,1)]⟩))
      (.tip ⟨⟨1,2,22⟩, ⟨1,2,5⟩, [(7,3), (11,1), (19,1), (31,1), (71,1), (83,1), (293,1), (829,1), (1171,1)]⟩))
    (.z
      (.y
        (.y
          (.tip ⟨⟨2,6,24⟩, ⟨1,2,6⟩, [(7,3), (11,1), (19,1), (31,1), (71,1), (83,1), (181,1), (293,1), (829,1), (1171,1), (1741,1)]⟩)
          (.tip ⟨⟨2,6,18⟩, ⟨1,2,6⟩, [(7,3), (11,1), (19,1), (71,1), (83,1), (181,1), (293,1), (829,1), (1171,1)]⟩))
        (.tip ⟨⟨3,2,15⟩, ⟨1,2,4⟩, [(7,3), (11,1), (19,1), (71,1), (83,1), (181,1), (829,1)]⟩))
      (.tip ⟨⟨1,2,17⟩, ⟨1,2,5⟩, [(7,3), (11,1), (19,1), (71,1), (83,1), (293,1), (829,1), (1171,1)]⟩)))⟩

private def block256 : Ticket := .three ⟨⟨30,1,4⟩,
  (.y
    (.z
      (.y
        (.y
          (.y
            (.y
              (.tip ⟨⟨4,15,16⟩, ⟨1,2,1⟩, [(11,1), (13,1), (17,1), (31,1), (61,1), (271,1)]⟩)
              (.tip ⟨⟨3,2,19⟩, ⟨1,2,1⟩, [(7,2), (11,1), (13,1), (17,1), (19,1), (31,1), (61,1), (271,1), (4561,1)]⟩))
            (.tip ⟨⟨4,15,20⟩, ⟨1,2,1⟩, [(7,1), (11,1), (13,1), (17,1), (31,1), (61,1), (271,1), (4561,1)]⟩))
          (.tip ⟨⟨2,6,8⟩, ⟨1,2,1⟩, [(7,2), (11,1), (13,1), (19,1), (31,2), (61,1)]⟩))
        (.tip ⟨⟨3,2,11⟩, ⟨1,2,1⟩, [(7,2), (11,1), (17,1), (19,1), (271,1)]⟩))
      (.y
        (.y
          (.y
            (.tip ⟨⟨2,6,8⟩, ⟨1,2,0⟩, [(7,2), (11,1), (13,1), (31,2), (61,1), (331,1)]⟩)
            (.tip ⟨⟨2,6,16⟩, ⟨1,2,0⟩, [(11,1), (13,1), (17,1), (31,1), (61,1), (271,1)]⟩))
          (.tip ⟨⟨2,6,6⟩, ⟨1,2,0⟩, [(7,2), (11,1), (13,1), (31,2), (61,1)]⟩))
        (.tip ⟨⟨3,2,9⟩, ⟨1,2,0⟩, [(7,2), (11,1), (17,1), (271,1)]⟩)))
    (.z
      (.tip ⟨⟨1,2,18⟩, ⟨1,2,1⟩, [(7,2), (11,1), (13,1), (17,1), (19,1), (31,1), (61,1), (271,1)]⟩)
      (.tip ⟨⟨1,2,16⟩, ⟨1,2,0⟩, [(7,2), (11,1), (13,1), (17,1), (31,1), (61,1), (271,1)]⟩)))⟩

private def block257 : Ticket := .five ⟨⟨16,1,2⟩,
  (.y
    (.z
      (.tip ⟨⟨1,2,19⟩, ⟨1,2,3⟩, [(13,1), (79,1), (157,1), (313,1), (383,1), (11489,1)]⟩)
      (.tip ⟨⟨1,2,15⟩, ⟨1,2,2⟩, [(7,1), (13,1), (79,1), (157,1), (313,1), (11489,1)]⟩))
    (.z
      (.tip ⟨⟨1,2,20⟩, ⟨1,2,5⟩, [(13,1), (17,1), (79,1), (157,1), (313,1), (383,1), (11489,1)]⟩)
      (.tip ⟨⟨1,2,12⟩, ⟨1,2,2⟩, [(13,1), (79,1), (157,1), (313,1), (11489,1)]⟩)))⟩

private def block258 : Ticket := .three ⟨⟨24,1,3⟩,
  (.y
    (.z
      (.y
        (.y
          (.tip ⟨⟨3,2,13⟩, ⟨1,2,2⟩, [(7,2), (13,1), (29,1), (41,1), (73,1), (463,1), (6481,1)]⟩)
          (.tip ⟨⟨2,6,16⟩, ⟨1,2,2⟩, [(7,1), (13,1), (29,1), (41,1), (73,1), (463,1), (6481,1)]⟩))
        (.tip ⟨⟨2,6,10⟩, ⟨1,2,2⟩, [(7,2), (13,1), (19,1), (37,1), (41,1), (73,1)]⟩))
      (.y
        (.y
          (.y
            (.y
              (.y
                (.tip ⟨⟨12,15,14⟩, ⟨1,2,3⟩, [(7,1), (13,1), (19,1), (37,1), (41,1), (73,1), (6481,1)]⟩)
                (.tip ⟨⟨6,6,8⟩, ⟨1,2,1⟩, [(7,1), (41,1)]⟩))
              (.tip ⟨⟨4,15,10⟩, ⟨1,2,3⟩, [(7,2), (13,1), (19,1), (37,1), (41,1), (73,1)]⟩))
            (.tip ⟨⟨3,2,9⟩, ⟨1,2,1⟩, [(7,2), (13,1), (19,2), (37,1), (41,1), (73,1), (6481,1)]⟩))
          (.tip ⟨⟨2,6,8⟩, ⟨1,2,1⟩, [(7,2), (13,1), (37,1), (41,1), (73,1)]⟩))
        (.tip ⟨⟨2,6,6⟩, ⟨1,2,1⟩, [(7,2), (13,1), (41,1)]⟩)))
    (.z
      (.y
        (.y
          (.y
            (.y
              (.y
                (.y
                  (.tip ⟨⟨24,15,13⟩, ⟨1,2,2⟩, [(7,1), (11,1), (13,1), (73,1), (241,1), (6481,1)]⟩)
                  (.tip ⟨⟨8,15,9⟩, ⟨1,2,2⟩, [(7,1), (13,1), (17,1)]⟩))
                (.tip ⟨⟨6,6,7⟩, ⟨1,2,2⟩, [(7,2), (13,1), (19,1)]⟩))
              (.tip ⟨⟨4,15,5⟩, ⟨1,2,2⟩, [(7,2), (41,1)]⟩))
            (.tip ⟨⟨2,6,17⟩, ⟨1,2,2⟩, [(7,1), (13,1), (29,1), (37,1), (41,1), (73,1), (463,1), (6481,1)]⟩))
          (.tip ⟨⟨2,6,9⟩, ⟨1,2,2⟩, [(7,2), (13,1), (19,1), (41,1), (73,1)]⟩))
        (.tip ⟨⟨2,6,7⟩, ⟨1,2,2⟩, [(7,2), (19,1), (41,1)]⟩))
      (.tip ⟨⟨1,2,8⟩, ⟨1,2,1⟩, [(7,2), (13,1), (19,2), (37,1), (41,1), (73,1)]⟩)))⟩

private def block259 : Ticket := .three ⟨⟨24,1,2⟩,
  (.y
    (.z
      (.tip ⟨⟨1,2,8⟩, ⟨1,2,2⟩, [(7,2), (13,1), (19,1), (41,1)]⟩)
      (.tip ⟨⟨1,2,6⟩, ⟨1,2,1⟩, [(7,2), (13,1), (41,1)]⟩))
    (.z
      (.tip ⟨⟨1,2,7⟩, ⟨1,2,2⟩, [(7,2), (19,1), (41,1)]⟩)
      (.tip ⟨⟨1,2,5⟩, ⟨1,2,1⟩, [(7,2), (41,1)]⟩)))⟩

private def block260 : Ticket := .five ⟨⟨16,1,0⟩,
  (.y
    (.z
      (.z (.tip ⟨⟨1,2,7⟩, ⟨2,2,3⟩, [(17,1)]⟩) (.tip ⟨⟨1,2,7⟩, ⟨2,2,1⟩, [(13,1)]⟩))
      (.tip ⟨⟨1,2,5⟩, ⟨1,2,1⟩, [(13,1)]⟩))
    (.z
      (.z (.tip ⟨⟨1,2,8⟩, ⟨2,2,3⟩, [(13,1), (17,1)]⟩) (.tip ⟨⟨1,2,6⟩, ⟨2,2,1⟩, []⟩))
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,1⟩, []⟩)))⟩

private def block261 : Ticket := .five ⟨⟨20,1,2⟩,
  (.y
    (.z
      (.tip ⟨⟨1,2,7⟩, ⟨1,2,8⟩, [(29,1), (41,1), (509,1), (521,1), (9161,1)]⟩)
      (.tip ⟨⟨1,2,7⟩, ⟨1,2,7⟩, [(13,1), (29,1), (509,1), (521,1), (9161,1)]⟩))
    (.z
      (.tip ⟨⟨1,2,8⟩, ⟨1,2,8⟩, [(11,1), (29,1), (509,1), (521,1), (9161,1)]⟩)
      (.tip ⟨⟨1,2,6⟩, ⟨1,2,7⟩, [(29,1), (509,1), (521,1), (9161,1)]⟩)))⟩

private def block262 : Ticket := .five ⟨⟨16,1,1⟩,
  (.y
    (.z
      (.tip ⟨⟨1,2,12⟩, ⟨1,2,3⟩, [(383,1), (11489,1)]⟩)
      (.tip ⟨⟨1,2,6⟩, ⟨1,2,2⟩, [(13,1), (11489,1)]⟩))
    (.z
      (.tip ⟨⟨1,2,13⟩, ⟨1,2,3⟩, [(13,1), (383,1), (11489,1)]⟩)
      (.tip ⟨⟨1,2,5⟩, ⟨1,2,2⟩, [(11489,1)]⟩)))⟩

private def block263 : Ticket := .five ⟨⟨15,1,1⟩,
  (.y
    (.z
      (.y
        (.y
          (.y
            (.y
              (.tip ⟨⟨4,15,10⟩, ⟨1,2,1⟩, [(7,1), (31,1), (181,1), (1741,1)]⟩)
              (.tip ⟨⟨4,15,6⟩, ⟨1,2,1⟩, [(31,1), (181,1)]⟩))
            (.tip ⟨⟨2,6,10⟩, ⟨1,2,5⟩, [(7,2), (11,1), (13,1), (19,1), (71,1), (181,1), (1741,1)]⟩))
          (.tip ⟨⟨3,2,7⟩, ⟨1,2,3⟩, [(7,2), (13,1), (19,1), (71,1), (181,1)]⟩))
        (.tip ⟨⟨3,2,3⟩, ⟨1,2,1⟩, [(7,2), (19,1), (181,1)]⟩))
      (.tip ⟨⟨1,2,15⟩, ⟨1,2,4⟩, [(7,2), (11,1), (13,1), (19,1), (31,1), (71,1), (181,1), (1741,1)]⟩))
    (.z
      (.y
        (.y
          (.tip ⟨⟨3,2,14⟩, ⟨1,2,5⟩, [(7,2), (11,1), (13,2), (19,1), (31,1), (71,1), (181,1), (1741,1)]⟩)
          (.tip ⟨⟨3,2,6⟩, ⟨1,2,3⟩, [(7,2), (19,1), (71,1), (181,1)]⟩))
        (.tip ⟨⟨3,2,4⟩, ⟨1,2,1⟩, [(7,2), (13,1), (19,1), (181,1)]⟩))
      (.tip ⟨⟨1,2,10⟩, ⟨1,2,4⟩, [(7,2), (11,1), (13,1), (19,1), (71,1), (181,1), (1741,1)]⟩)))⟩

private def block264 : Ticket := .five ⟨⟨12,1,1⟩,
  (.y
    (.z
      (.z
        (.y
          (.y
            (.y
              (.y
                (.y (.tip ⟨⟨6,6,11⟩, ⟨2,2,5⟩, [(7,2), (19,1), (31,1)]⟩) (.tip ⟨⟨12,15,5⟩, ⟨1,2,4⟩, [(7,1)]⟩))
                (.tip ⟨⟨4,15,9⟩, ⟨1,2,4⟩, [(7,2), (13,1), (31,1), (601,1)]⟩))
              (.tip ⟨⟨2,6,13⟩, ⟨1,2,4⟩, [(7,2), (13,1), (19,1), (31,1), (43,1), (601,1)]⟩))
            (.tip ⟨⟨2,6,11⟩, ⟨1,2,4⟩, [(7,2), (13,1), (19,1), (31,1), (601,1)]⟩))
          (.tip ⟨⟨2,6,5⟩, ⟨1,2,4⟩, [(7,2), (13,1), (19,1)]⟩))
        (.tip ⟨⟨1,2,12⟩, ⟨2,2,3⟩, [(7,2), (13,1), (19,1), (31,1)]⟩))
      (.tip ⟨⟨1,2,10⟩, ⟨1,2,3⟩, [(7,2), (13,1), (19,1), (31,1)]⟩))
    (.z
      (.z
        (.y
          (.y
            (.y
              (.y
                (.tip ⟨⟨4,15,10⟩, ⟨2,2,5⟩, [(7,2), (11,1), (13,1), (43,1), (601,1)]⟩)
                (.tip ⟨⟨4,15,6⟩, ⟨1,2,4⟩, [(7,2), (13,1), (43,1), (601,1)]⟩))
              (.tip ⟨⟨2,6,6⟩, ⟨1,2,4⟩, [(7,2), (13,1), (19,1), (601,1)]⟩))
            (.tip ⟨⟨2,6,8⟩, ⟨1,2,4⟩, [(7,2), (13,1), (19,1), (43,1), (601,1)]⟩))
          (.tip ⟨⟨2,6,10⟩, ⟨1,2,4⟩, [(7,2), (13,1), (19,1), (31,1)]⟩))
        (.tip ⟨⟨1,2,7⟩, ⟨2,2,3⟩, [(7,2), (13,1), (19,1)]⟩))
      (.tip ⟨⟨1,2,5⟩, ⟨1,2,3⟩, [(7,2), (13,1), (19,1)]⟩)))⟩

private def block265 : Ticket := .three ⟨⟨12,1,1⟩,
  (.y
    (.z
      (.tip ⟨⟨1,2,7⟩, ⟨1,2,2⟩, [(7,2), (13,1), (19,1), (73,1)]⟩)
      (.tip ⟨⟨1,2,5⟩, ⟨1,2,1⟩, [(7,2), (13,1), (73,1)]⟩))
    (.z
      (.tip ⟨⟨1,2,6⟩, ⟨1,2,2⟩, [(7,2), (13,1), (19,1)]⟩)
      (.tip ⟨⟨1,2,4⟩, ⟨1,2,1⟩, [(7,2), (13,1)]⟩)))⟩

private def block266 : Ticket := .five ⟨⟨12,1,2⟩,
  (.y
    (.z
      (.tip ⟨⟨1,2,17⟩, ⟨1,2,3⟩, [(7,3), (11,1), (13,1), (31,1), (43,1), (601,1)]⟩)
      (.tip ⟨⟨1,2,13⟩, ⟨1,2,2⟩, [(7,3), (13,1), (31,1), (601,1)]⟩))
    (.z
      (.tip ⟨⟨1,2,12⟩, ⟨1,2,3⟩, [(7,3), (11,1), (13,1), (43,1), (601,1)]⟩)
      (.tip ⟨⟨1,2,8⟩, ⟨1,2,2⟩, [(7,3), (13,1), (601,1)]⟩)))⟩

private def block267 : Ticket := .five ⟨⟨12,1,0⟩,
  (.y
    (.z (.tip ⟨⟨1,2,3⟩, ⟨1,2,3⟩, [(7,2), (13,1)]⟩) (.tip ⟨⟨1,2,5⟩, ⟨1,2,2⟩, [(7,1)]⟩))
    (.z (.tip ⟨⟨1,2,8⟩, ⟨1,2,3⟩, [(7,2), (13,1), (31,1)]⟩) (.tip ⟨⟨1,2,2⟩, ⟨1,2,2⟩, []⟩)))⟩

private def block268 : Ticket := .five ⟨⟨9,1,1⟩,
  (.y
    (.z (.tip ⟨⟨1,2,3⟩, ⟨1,2,1⟩, [(83,1), (829,1)]⟩) (.tip ⟨⟨1,2,1⟩, ⟨1,2,0⟩, [(829,1)]⟩))
    (.z (.tip ⟨⟨1,2,6⟩, ⟨1,2,1⟩, [(7,1), (83,1), (829,1)]⟩) (.tip ⟨⟨1,2,2⟩, ⟨1,2,0⟩, [(19,1)]⟩)))⟩

private def block269 : Ticket := .five ⟨⟨5,1,0⟩,
  (.y
    (.z (.tip ⟨⟨1,2,5⟩, ⟨1,2,3⟩, [(11,1), (71,1)]⟩) (.tip ⟨⟨1,2,3⟩, ⟨1,2,2⟩, [(71,1)]⟩))
    (.z (.tip ⟨⟨1,2,2⟩, ⟨1,2,1⟩, [(11,1)]⟩) (.tip ⟨⟨1,2,0⟩, ⟨1,2,0⟩, []⟩)))⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 40000000 in
private def certificate : Tree Ticket :=
  (.z
    (.z
      (.z
        (.z
          (.y
            (.z
              (.z
                (.z
                  (.z
                    (.z
                      (.y
                      (.y
                      (.z
                      (.y
                      (.z
                      (.x
                      (.x
                      (.z
                      (.y
                      (.y
                      (.x
                      (.x
                      (.x
                      (.x
                      (.y
                      (.x
                      (.y
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.z
                      (.x
                      (.y
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.z
                      (.y
                      (.z
                      (.z
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x (.y (.tip block098) (.tip block051)) (.y (.tip block096) (.tip block044)))
                      (.tip block097))
                      (.tip block049))
                      (.tip block045))
                      (.tip block043))
                      (.tip block042))
                      (.tip block046))
                      (.tip block048))
                      (.tip block047))
                      (.tip block041))
                      (.tip block040))
                      (.x (.x (.x (.tip block080) (.tip block078)) (.tip block079)) (.tip block077)))
                      (.y
                      (.x (.x (.x (.tip block099) (.tip block094)) (.tip block093)) (.tip block095))
                      (.tip block085)))
                      (.z (.z (.tip block087) (.tip block088)) (.tip block089)))
                      (.tip block074))
                      (.z
                      (.y
                      (.x
                      (.z
                      (.z
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.y (.x (.tip block166) (.tip block154)) (.x (.tip block168) (.tip block155)))
                      (.tip block165))
                      (.tip block158))
                      (.tip block198))
                      (.tip block157))
                      (.tip block160))
                      (.tip block169))
                      (.x (.x (.x (.tip block161) (.tip block191)) (.tip block170)) (.tip block162)))
                      (.y
                      (.x
                      (.x
                      (.x (.x (.x (.tip block174) (.tip block172)) (.tip block171)) (.tip block175))
                      (.tip block173))
                      (.tip block176))
                      (.tip block177)))
                      (.tip block167))
                      (.z
                      (.z
                      (.x
                      (.y
                      (.x
                      (.x
                      (.x
                      (.x
                      (.y (.tip block154) (.tip block155))
                      (.y (.z (.tip block163) (.tip block164)) (.tip block168)))
                      (.tip block158))
                      (.tip block160))
                      (.tip block156))
                      (.tip block159))
                      (.tip block169))
                      (.x (.x (.x (.tip block161) (.tip block191)) (.tip block170)) (.tip block162)))
                      (.tip block178)))
                      (.tip block183)))
                      (.tip block179))
                      (.tip block100))
                      (.tip block075))
                      (.tip block039))
                      (.tip block038))
                      (.tip block180))
                      (.tip block181))
                      (.tip block037))
                      (.tip block036))
                      (.tip block182))
                      (.tip block076))
                      (.tip block050))
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.z
                      (.z
                      (.z
                      (.y
                      (.y
                      (.x
                      (.x (.y (.x (.tip block067) (.tip block068)) (.tip block069)) (.tip block071))
                      (.tip block072))
                      (.tip block091))
                      (.tip block073))
                      (.tip block052))
                      (.tip block081))
                      (.tip block086))
                      (.z
                      (.z
                      (.y
                      (.z
                      (.y
                      (.x
                      (.y
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x (.y (.tip block207) (.tip block145)) (.y (.tip block193) (.tip block195)))
                      (.tip block197))
                      (.tip block190))
                      (.tip block188))
                      (.tip block141))
                      (.tip block189))
                      (.tip block146))
                      (.tip block196))
                      (.tip block142))
                      (.tip block208))
                      (.tip block136))
                      (.tip block143))
                      (.tip block129))
                      (.y
                      (.y (.x (.x (.tip block139) (.tip block140)) (.tip block147)) (.tip block144))
                      (.tip block138)))
                      (.tip block149))
                      (.tip block151))
                      (.tip block153)))
                      (.tip block206))
                      (.tip block205))
                      (.tip block148))
                      (.tip block070)))
                      (.tip block186))
                      (.x
                      (.x
                      (.y
                      (.y
                      (.y
                      (.y
                      (.y
                      (.y
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.z
                      (.z
                      (.x
                      (.z (.x (.tip block007) (.tip block000)) (.tip block083))
                      (.z (.tip block004) (.tip block082)))
                      (.x (.x (.tip block001) (.tip block008)) (.tip block005)))
                      (.x
                      (.x (.x (.y (.tip block003) (.tip block002)) (.tip block185)) (.tip block006))
                      (.tip block009)))
                      (.tip block010))
                      (.tip block011))
                      (.tip block012))
                      (.tip block014))
                      (.tip block013))
                      (.tip block015))
                      (.tip block016))
                      (.tip block035))
                      (.x
                      (.z
                      (.x
                      (.x
                      (.x
                      (.y
                      (.x
                      (.y
                      (.x
                      (.x
                      (.x
                      (.z
                      (.z
                      (.x (.tip block022) (.tip block028))
                      (.x
                      (.x (.y (.x (.tip block026) (.tip block023)) (.tip block053)) (.tip block024))
                      (.tip block030)))
                      (.tip block031))
                      (.tip block034))
                      (.tip block019))
                      (.tip block033))
                      (.z
                      (.x
                      (.z
                      (.x (.tip block056) (.tip block031))
                      (.x
                      (.x (.x (.z (.tip block055) (.tip block054)) (.tip block057)) (.tip block058))
                      (.tip block059)))
                      (.tip block062))
                      (.tip block063)))
                      (.tip block017))
                      (.x
                      (.x
                      (.x
                      (.y
                      (.z (.z (.x (.tip block064) (.tip block031)) (.tip block065)) (.tip block066))
                      (.x
                      (.x
                      (.x
                      (.z (.z (.x (.tip block022) (.tip block021)) (.tip block031)) (.tip block025))
                      (.tip block033))
                      (.tip block019))
                      (.tip block034)))
                      (.tip block029))
                      (.tip block018))
                      (.tip block027)))
                      (.tip block061))
                      (.tip block060))
                      (.tip block032))
                      (.tip block084))
                      (.tip block020)))
                      (.tip block215))
                      (.tip block219))
                      (.tip block092))
                      (.tip block090))
                      (.tip block101))
                      (.y
                      (.y
                      (.x
                      (.x
                      (.z
                      (.x
                      (.x
                      (.x
                      (.z
                      (.z
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.y
                      (.x (.y (.y (.tip block120) (.tip block121)) (.tip block131)) (.tip block130))
                      (.tip block204))
                      (.tip block118))
                      (.tip block109))
                      (.tip block107))
                      (.tip block132))
                      (.tip block105))
                      (.tip block104))
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.z
                      (.y
                      (.y
                      (.y (.y (.y (.tip block213) (.tip block214)) (.tip block218)) (.tip block112))
                      (.tip block111))
                      (.tip block135))
                      (.tip block202))
                      (.y (.y (.x (.tip block134) (.tip block133)) (.tip block128)) (.tip block209)))
                      (.tip block113))
                      (.tip block123))
                      (.tip block114))
                      (.tip block115))
                      (.tip block116)))
                      (.y
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.x
                      (.y
                      (.x
                      (.z
                      (.z (.y (.y (.tip block214) (.tip block218)) (.tip block187)) (.tip block119))
                      (.tip block124))
                      (.y
                      (.y
                      (.x (.z (.x (.tip block211) (.tip block212)) (.tip block203)) (.tip block201))
                      (.tip block102))
                      (.tip block103)))
                      (.tip block217))
                      (.tip block122))
                      (.tip block194))
                      (.tip block106))
                      (.tip block210))
                      (.tip block199))
                      (.tip block110))
                      (.tip block108))
                      (.tip block117))
                      (.tip block137)))
                      (.tip block126))
                      (.tip block125))
                      (.tip block127))
                      (.tip block152))
                      (.tip block192))
                      (.tip block200))
                      (.tip block150))
                      (.tip block184)))
                      (.tip block216)))
                      (.tip block220))
                      (.tip block238))
                      (.tip block228))
                      (.tip block227))
                      (.tip block226))
                      (.tip block225))
                      (.tip block224))
                      (.tip block223))
                      (.tip block222))
                      (.tip block237))
                      (.tip block236))
                      (.tip block235))
                      (.tip block234))
                      (.tip block233))
                      (.tip block232))
                      (.tip block231))
                      (.tip block230))
                      (.tip block229))
                      (.tip block221))
                      (.tip block242))
                      (.tip block241))
                      (.tip block240))
                      (.tip block239))
                      (.tip block243))
                      (.tip block244))
                      (.tip block245))
                      (.tip block249))
                      (.tip block248))
                      (.tip block247))
                      (.tip block246))
                      (.tip block251))
                      (.tip block250))
                      (.tip block252))
                      (.tip block254))
                      (.tip block253))
                      (.tip block255))
                      (.tip block256))
                      (.tip block257))
                      (.tip block259))
                      (.tip block258))
                      (.tip block264))
                    (.tip block260))
                  (.tip block261))
                (.tip block263))
              (.tip block262))
            (.tip block265))
          (.tip block267))
        (.tip block266))
      (.tip block268))
    (.tip block269))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 40000000 in
theorem certificate_checked : certificate.fold place = fullBox := by
  decide +kernel

end A162657.SmoothProof

namespace A162657
open SmoothProof

theorem smooth_all (a b c : ℕ) :
    ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors,d : ℕ) : ℚ) / (m : ℚ)).den = 2^a*3^b*5^c :=
  finish _ certificate_checked a b c

end A162657

theorem OMA.solution : OMA.R_oeis_a162657_R2.H1 := by
  intro a b c
  exact A162657.smooth_all a b c
