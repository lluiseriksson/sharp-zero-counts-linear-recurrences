import Init
namespace Families

structure Four where
  a : Int
  b : Int
  c : Int
  d : Int

def salem (a : Int) : Nat → Four
  | 0 => ⟨0,0,1,0⟩
  | i+1 =>
    let w := salem a i
    ⟨w.b,w.c,w.d,a*w.d-w.c+a*w.b-w.a⟩

def S (a : Int) (n : Nat) := (salem a n).a

theorem salemLaw (a : Int) (n : Nat) :
    S a (n+4) = a*S a (n+3)-S a (n+2)+a*S a (n+1)-S a n := rfl

theorem salemStart (a : Int) :
    S a 0 = 0 ∧ S a 1 = 0 ∧ S a 2 = 1 ∧ S a 3 = 0 ∧ S a 4 = -1 ∧
    S a 5 = 0 ∧ S a 6 = 0 ∧ S a 7 = -a := by
  simp [S, salem]
  <;> omega

theorem salemTail (a : Int) (ha : 3 ≤ a) (n : Nat) :
    S a (n+7) < 0 ∧ S a (n+7) ≤ S a (n+6) ∧
    S a (n+6) ≤ S a (n+5) ∧ S a (n+5) ≤ 0 ∧ S a (n+7) ≤ S a (n+4) := by
  induction n with
  | zero =>
    obtain ⟨_,_,_,_,h4,h5,h6,h7⟩ := salemStart a
    simp only [Nat.zero_add, h4,h5,h6,h7]
    omega
  | succ n ih =>
    obtain ⟨h1,h2,h3,h4,h5⟩ := ih
    have hu := Int.mul_le_mul_of_nonneg_right ha (Int.neg_nonneg.mpr (Int.le_of_lt h1))
    have hv := Int.mul_nonneg (show 0 ≤ a by omega) (Int.neg_nonneg.mpr h4)
    rw [Int.mul_neg, Int.mul_neg] at hu
    rw [Int.mul_neg] at hv
    have e : S a (n+8) = a*S a (n+7)-S a (n+6)+a*S a (n+5)-S a (n+4) :=
      salemLaw a (n+4)
    change S a (n+8) < 0 ∧ S a (n+8) ≤ S a (n+7) ∧
      S a (n+7) ≤ S a (n+6) ∧ S a (n+6) ≤ 0 ∧ S a (n+8) ≤ S a (n+5)
    omega

theorem salemZeros (a : Int) (ha : 3 ≤ a) (n : Nat) :
    S a n = 0 ↔ n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 6 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,_⟩ := salemStart a
  by_cases h : n < 7
  · have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · have ht := (salemTail a ha (n-7)).1
    rw [Nat.sub_add_cancel (by omega)] at ht
    omega

structure Five extends Four where
  e : Int

def pisot (a t : Int) : Nat → Five
  | 0 => ⟨⟨0,-(24*t-5),0,t⟩,0⟩
  | i+1 =>
    let w := pisot a t i
    ⟨⟨w.b,w.c,w.d,w.e⟩,a*w.e-(24*t-5)*w.d+24*w.c-t*w.b+w.a⟩

def P (a t : Int) (n : Nat) := (pisot a t n).a

theorem pisotLaw (a t : Int) (n : Nat) :
    P a t (n+5) = a*P a t (n+4)-(24*t-5)*P a t (n+3)+24*P a t (n+2)
      -t*P a t (n+1)+P a t n := rfl

theorem pisotStart (a t : Int) (h : 5*a = t*t) :
    P a t 0 = 0 ∧ P a t 2 = 0 ∧ P a t 4 = 0 ∧ P a t 5 = 0 ∧
    P a t 6 = 5 ∧ P a t 7 = 0 ∧ P a t 8 = t-5*(24*t-5) := by
  have v5 : P a t 5 = 0 := by
    simp [P, pisot, Int.mul_comm, Int.mul_neg]
    <;> omega
  have v6 : P a t 6 = 5 := by
    rw [pisotLaw a t 1, v5]
    change a*0-(24*t-5)*0+24*t-t*0+(-(24*t-5)) = 5
    simp
    <;> omega
  have v7 : P a t 7 = 0 := by
    rw [pisotLaw a t 2, v6, v5]
    change a*5-(24*t-5)*0+24*0-t*t+0 = 0
    rw [Int.mul_comm a 5]
    omega
  refine ⟨rfl,rfl,rfl,v5,v6,v7,?_⟩
  rw [pisotLaw a t 3, v7, v6, v5]
  change a*0-(24*t-5)*5+24*0-t*0+t = _
  rw [Int.mul_comm _ 5]
  omega

def pisotParams (k : Int) : Int := 36+49*k

theorem pisotRelation (k : Int) : 5*(5*pisotParams k*pisotParams k) =
    (5*pisotParams k)*(5*pisotParams k) := by
  rw [Int.mul_comm 5 (5*pisotParams k*pisotParams k), Int.mul_assoc, Int.mul_comm (pisotParams k) 5]

def gauss : Nat → Int × Int
  | 0 => (1,0)
  | n+1 =>
    let (x,y) := gauss n
    (3*x-4*y,4*x+3*y)

theorem normStep (x y : Int) :
    (3*x-4*y)*(3*x-4*y)+(4*x+3*y)*(4*x+3*y) = 25*(x*x+y*y) := by
  simp only [Int.mul_sub, Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_assoc]
  simp only [Int.mul_left_comm x (3 : Int), Int.mul_left_comm x (4 : Int),
    Int.mul_left_comm y (3 : Int), Int.mul_left_comm y (4 : Int), Int.mul_comm y x]
  omega

theorem gaussNorm (n : Nat) :
    (gauss n).1*(gauss n).1+(gauss n).2*(gauss n).2 = (5:Int)^n * 5^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [gauss, normStep, ih, Int.pow_succ]
    rw [Int.mul_assoc, Int.mul_left_comm 5, ← Int.mul_assoc _ _ (5*5), Int.mul_comm _ (5*5)]
    omega

theorem square (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have l : 0 ≤ -x := by omega
    simpa [Int.neg_mul_neg] using Int.mul_nonneg l l

theorem chebyshev (x y d : Int) (h : x*x+y*y = d*d) :
    25*(x*x-y*y)-60*(x*d)+43*(d*d) = 2*((5*x-3*d)*(5*x-3*d)) := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc]
  simp only [Int.mul_left_comm x (5 : Int), Int.mul_left_comm x (3 : Int),
    Int.mul_left_comm d (3 : Int), Int.mul_left_comm d (5 : Int), Int.mul_comm d x]
  omega

theorem harmonicBound (n : Nat) :
    let (x,y) := gauss n;
    -43*((5:Int)^n*5^n) ≤ 25*(x*x-y*y)-60*(x*5^n) := by
  have h := chebyshev _ _ _ (gaussNorm n)
  have s := square (5*(gauss n).1-3*(5:Int)^n)
  dsimp
  omega

theorem fourthSign (q b d : Int) (hq : 0 < q) (hb : 0 < b) (hd : 0 < d) :
    q^3*((gauss 3).1*125) - b*d*((gauss 6).1) < 0 := by
  have h1 := Int.pow_pos (m := 3) hq
  have h2 := Int.mul_pos hb hd
  rw [show (gauss 3).1 = -117 by decide, show (gauss 6).1 = 11753 by decide]
  omega

end Families

namespace Seven

def multiplicity (u v w x : Nat) : Nat :=
  if (x^4+u*x^2+v*x+w) % 7 != 0 then 0
  else if (4*x^3+2*u*x+v+5) % 7 != 0 then 1
  else if (6*x^2+u) % 7 != 0 then 2
  else if 4*x % 7 != 0 then 3
  else 4

def score (u v w : Nat) : Nat :=
  ((List.range 7).map (multiplicity u v w)).sum

def grid := List.range 7

set_option maxHeartbeats 10000000 in
theorem ceiling (u v w : Nat) (hu : u < 7) (hv : v < 7) (hw : w < 7) :
    score u v w ≤ 5 := by
  have check : (grid.all fun a => grid.all fun b => grid.all fun c =>
      decide (score a b c ≤ 5)) = true := by decide +kernel
  have l := List.all_eq_true.mp check u (List.mem_range.mpr hu)
  have m := List.all_eq_true.mp l v (List.mem_range.mpr hv)
  exact of_decide_eq_true (List.all_eq_true.mp m w (List.mem_range.mpr hw))

theorem attained : score 1 0 1 = 5 := by decide +kernel
end Seven

namespace Families

theorem pisotGrowth (a t x y z u v : Int) (ht : 180 ≤ t) (ha : 5*a = t*t)
    (hx : x < 0) (hy : x ≤ y) (hz : z ≤ -x) (hu : x ≤ u) (hv : v ≤ -x) :
    a*x-(24*t-5)*y+24*z-t*u+v ≤ x := by
  have hh := Int.mul_le_mul_of_nonneg_right ht (show 0 ≤ t by omega)
  have he : (24*t-5)+t+26 ≤ a := by omega
  have he' := Int.mul_le_mul_of_nonneg_right he (show 0 ≤ -x by omega)
  simp only [Int.add_mul, Int.mul_neg] at he'
  have hy' := Int.mul_le_mul_of_nonneg_left hy (show 0 ≤ 24*t-5 by omega)
  have hu' := Int.mul_le_mul_of_nonneg_left hu (show 0 ≤ t by omega)
  omega

def cone (x y z u v : Int) : Prop :=
  x < 0 ∧ x ≤ y ∧ y ≤ -x ∧ x ≤ z ∧ z ≤ -x ∧ x ≤ u ∧ u ≤ -x ∧ x ≤ v ∧ v ≤ -x

theorem pisotTail (a t : Int) (ht : 180 ≤ t) (ha : 5*a = t*t) (n : Nat) :
    cone (P a t (n+8)) (P a t (n+7)) (P a t (n+6)) (P a t (n+5)) (P a t (n+4)) := by
  induction n with
  | zero =>
    obtain ⟨_,_,h4,h5,h6,h7,h8⟩ := pisotStart a t ha
    simp only [cone, Nat.zero_add,h4,h5,h6,h7,h8]
    omega
  | succ n ih =>
    obtain ⟨hx,hy,hy',hz,hz',hu,hu',hv,hv'⟩ := ih
    have grow := pisotGrowth a t _ _ _ _ _ ht ha hx hy hz' hu hv'
    have hh : P a t (n+9) ≤ P a t (n+8) := by
      exact Int.le_trans (Int.le_of_eq (pisotLaw a t (n+4))) grow
    change cone (P a t (n+9)) (P a t (n+8)) (P a t (n+7)) (P a t (n+6)) (P a t (n+5))
    unfold cone
    omega

theorem pisotZeros (a t : Int) (ht : 180 ≤ t) (ha : 5*a = t*t) (n : Nat) :
    P a t n = 0 ↔ n = 0 ∨ n = 2 ∨ n = 4 ∨ n = 5 ∨ n = 7 := by
  obtain ⟨h0,h2,h4,h5,h6,h7,_⟩ := pisotStart a t ha
  have h1 : P a t 1 = -(24*t-5) := rfl
  have h3 : P a t 3 = t := rfl
  by_cases h : n < 8
  · have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · have H := (pisotTail a t ht ha (n-8)).1
    rw [Nat.sub_add_cancel (by omega)] at H
    omega
end Families

namespace Families

def harmonic (A D u v : Int) (n : Nat) : Int :=
  let (x,y) := gauss n
  A*v^n*(5^n*5^n) + D*u^n*(25*(x*x-y*y)-60*(x*5^n))

theorem harmonicIff (A D u v : Int) (hd : 0 < D) (hu : 0 < u) (hv : u ≤ v) :
    (∀ n, 0 ≤ harmonic A D u v n) ↔ 35*D ≤ A ∧ 43*(D*u) ≤ A*v := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    change 0 ≤ A*v^0*(5^0*5^0)+D*u^0*(-35) at h0
    change 0 ≤ A*v^1*(5^1*5^1)+D*u^1*(-1075) at h1
    simp only [Int.pow_zero, Int.pow_one, Int.mul_one] at h0 h1
    omega
  · rintro ⟨h0,h1⟩
    have w (n : Nat) : 43*(D*u^(n+1)) ≤ A*v^(n+1) := by
      induction n with
      | zero => simpa only [Nat.zero_add, Int.pow_one] using h1
      | succ n ih =>
        have r := Int.mul_le_mul_of_nonneg_right ih (Int.le_of_lt hu)
        have g : 0 ≤ A*v^(n+1) := Int.mul_nonneg (by omega) (Int.pow_nonneg (by omega))
        have t := Int.mul_le_mul_of_nonneg_left hv g
        rw [Int.pow_succ u (n+1), Int.pow_succ v (n+1), ← Int.mul_assoc D,
          ← Int.mul_assoc 43, ← Int.mul_assoc A]
        exact Int.le_trans r t
    intro n
    cases n with
    | zero =>
      change 0 ≤ A*v^0*(5^0*5^0)+D*u^0*(-35)
      simp only [Int.pow_zero, Int.mul_one]
      omega
    | succ n =>
      have t := Int.mul_le_mul_of_nonneg_right (w n)
        (square ((5:Int)^(n+1)))
      have z := Int.mul_le_mul_of_nonneg_left (harmonicBound (n+1))
        (Int.mul_nonneg (Int.le_of_lt hd) (Int.pow_nonneg (Int.le_of_lt hu)) :
          0 ≤ D*u^(n+1))
      rw [Int.mul_left_comm (D*u^(n+1)) (-43), ← Int.mul_assoc (-43)] at z
      dsimp only [harmonic, gauss]
      rw [Int.mul_assoc 43] at t
      rw [Int.mul_assoc (-43)] at z
      omega
end Families
